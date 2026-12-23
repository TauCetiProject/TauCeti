/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import TauCeti.Order.WellFounded.Basic

/-!
# Choosing new vectors along a well-ordered index type

A family of vectors none of which lies in the span of the earlier ones is linearly independent.
Combined with choices by well-founded recursion this gives a recursion that picks, at each index
of a well-ordered type, an entry whose vector is new among the earlier entries of the same type
and whose label differs from the earlier labels.

## Main results

* `exists_forall_of_forall_exists_Iio`: choices along a well-founded order, where the condition at
  `j` depends only on the values below `j`.
* `linearIndependent_of_notMem_span_Iio`: vectors none of which is in the span of the earlier
  ones are linearly independent.
* `exists_forall_injective_linearIndependent_of_step`: the recursion; along the chosen family the
  labels are distinct and the vectors of each type are linearly independent.

## References

These follow `exists_forall_of_wellFoundedLT`, `linearIndependent_of_notMem_span_Iio` and
`TriangleEntry.exists_forall_mayFollow` in `src/New/Congruences/FirstOrder/TrianglePrimes.lean`,
folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

/-- **Choices along a well-founded order.** If, whenever values have been chosen at all indices
below `j` satisfying `P`, a value at `j` satisfying `P` exists, then a function satisfying `P`
at every index exists. Here `P j f x` may depend only on the earlier values `f`. -/
theorem exists_forall_of_forall_exists_Iio {J X : Type*} [Preorder J] [WellFoundedLT J]
    [Nonempty X] (P : ∀ j : J, (Set.Iio j → X) → X → Prop)
    (h_step : ∀ (f : J → X) (j : J), (∀ i : J, i < j → P i (fun k : Set.Iio i ↦ f k) (f i)) →
      ∃ x : X, P j (fun k : Set.Iio j ↦ f k) x) :
    ∃ f : J → X, ∀ j : J, P j (fun i : Set.Iio j ↦ f i) (f j) :=
  wellFounded_lt.exists_forall_of_forall_exists (X := fun _ ↦ X) (fun f j ↦ P j fun i ↦ f i)
    (fun j v _ _ h ↦ (congrArg (P j · v) (funext fun i ↦ h i.val i.property)).mp)
    fun j f ↦ h_step f j

/-- A family of vectors, none of which lies in the span of the earlier ones, is linearly
independent. -/
theorem linearIndependent_of_notMem_span_Iio {F V J : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [LinearOrder J] {v : J → V}
    (hv : ∀ j : J, v j ∉ Submodule.span F (v '' Set.Iio j)) : LinearIndependent F v := by
  refine linearIndependent_iff_linearIndepOn_finset.2 fun s ↦ (?_ : LinearIndepOn F v s)
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s h_lt ih =>
    rw [Finset.coe_insert]
    exact ih.insert fun h ↦ hv j (Submodule.span_mono
      (Set.image_mono (s := (s : Set J)) (t := Set.Iio j) fun x hx ↦ h_lt x hx) h)

/-- A family of vectors, none of which lies in the span of the earlier ones of the same type, is
linearly independent within each type. -/
theorem linearIndependent_of_notMem_span_Iio_of_eq {F V J T : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [LinearOrder J] {v : J → V} (ty : J → T)
    (hv : ∀ j : J, v j ∉ Submodule.span F (v '' {i | i < j ∧ ty i = ty j})) (e : T) :
    LinearIndependent F fun i : {i : J // ty i = e} ↦ v i := by
  refine linearIndependent_of_notMem_span_Iio fun j h ↦ hv j (Submodule.span_mono ?_ h)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, ⟨hi, i.property.trans j.property.symm⟩, rfl⟩

/-- **The triangle recursion.** Along a well-ordered linear order `J` with types `ty`, choose
entries `x : X` with a vector `r x` in an `F`-vector space and a label `p x`. Suppose that for
every family of earlier entries with distinct labels and with vectors independent within each
type, some new entry satisfies `Q`, has a label different from the earlier ones and a vector
outside the span of the earlier vectors of its type. Then a family satisfying `Q` at every
index exists, and along it the labels are distinct and the vectors are independent within each
type. -/
theorem exists_forall_injective_linearIndependent_of_step {J X V P T F : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [LinearOrder J] [WellFoundedLT J] [Nonempty X] (ty : J → T)
    (r : X → V) (p : X → P)
    (Q : ∀ j : J, (Set.Iio j → X) → X → Prop)
    (h_step : ∀ (j : J) (f : Set.Iio j → X), Function.Injective (p ∘ f) →
      LinearIndependent F (fun i : {i : Set.Iio j // ty i = ty j} ↦ r (f i)) →
      ∃ x : X, Q j f x ∧ (∀ i, p (f i) ≠ p x) ∧
        r x ∉ Submodule.span F (Set.range fun i : {i : Set.Iio j // ty i = ty j} ↦ r (f i))) :
    ∃ f : J → X, (∀ j : J, Q j (fun i : Set.Iio j ↦ f i) (f j)) ∧ Function.Injective (p ∘ f) ∧
      ∀ e : T, LinearIndependent F fun i : {i : J // ty i = e} ↦ r (f i) := by
  obtain ⟨f, hf⟩ := exists_forall_of_forall_exists_Iio (fun j (g : Set.Iio j → X) x ↦
    Q j g x ∧ (∀ i, p (g i) ≠ p x) ∧
      r x ∉ Submodule.span F (Set.range fun i : {i : Set.Iio j // ty i = ty j} ↦ r (g i)))
    fun f j h_prev ↦ h_step j _
      (Function.Injective.of_lt_imp_ne fun a b hab ↦ (h_prev b b.property).2.1 ⟨a, hab⟩)
      (linearIndependent_of_notMem_span_Iio fun i h ↦ (h_prev i i.val.property).2.2
        (Submodule.span_mono (by
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨⟨⟨k, hk⟩, k.property.trans i.property.symm⟩, rfl⟩) h))
  refine ⟨f, fun j ↦ (hf j).1,
    Function.Injective.of_lt_imp_ne fun a b hab ↦ (hf b).2.1 ⟨a, hab⟩, fun e ↦
    linearIndependent_of_notMem_span_Iio fun i h ↦ (hf i).2.2 (Submodule.span_mono ?_ h)⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨⟨⟨k, hk⟩, k.property.trans i.property.symm⟩, rfl⟩
