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
Combined with choices by well-founded recursion (`TauCeti.exists_forall_of_forall_exists_Iio`)
this gives a recursion that picks, at each index of a well-ordered type, an entry whose vector is
new among the earlier entries of the same type and whose label differs from the earlier labels.
It is used to choose the primes of a prime triangle (`TauCeti.GaloisRep.IsPrimeTriangle`), the
labels being the primes and the vectors their Kummer maps.

## Main results

* `TauCeti.linearIndependent_of_notMem_span_Iio`: vectors none of which is in the span of the
  earlier ones are linearly independent.
* `TauCeti.linearIndependent_fiber_of_notMem_span`: the same within each type.
* `TauCeti.exists_forall_injective_linearIndependent_of_step`: the recursion; along the chosen
  family the labels are distinct and the vectors of each type are linearly independent.

## References

These follow `exists_forall_of_wellFoundedLT`, `linearIndependent_of_notMem_span_Iio` and
`TriangleEntry.exists_forall_mayFollow` in `src/New/Congruences/FirstOrder/TrianglePrimes.lean`,
folder `grh` of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

namespace TauCeti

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
theorem linearIndependent_fiber_of_notMem_span {F V J T : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [LinearOrder J] {v : J → V} (ty : J → T)
    (hv : ∀ j : J, v j ∉ Submodule.span F (v '' {i | i < j ∧ ty i = ty j})) (e : T) :
    LinearIndependent F fun i : {i : J // ty i = e} ↦ v i := by
  refine linearIndependent_of_notMem_span_Iio fun j h ↦ hv j (Submodule.span_mono ?_ h)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, ⟨hi, i.property.trans j.property.symm⟩, rfl⟩

/-- **Recursive choice of independent vectors with distinct labels.** Along a well-ordered linear
order `J` with types `ty`, choose entries `x : X` with a vector `r x` in an `F`-vector space and a
label `p x`. Suppose that for every family of earlier entries satisfying `Q`, with distinct labels
and with the vectors of each type independent, some new entry satisfies `Q`, has a label
different from the earlier ones and a vector outside the span of the earlier vectors of its type.
Then a family satisfying `Q` at every index exists, and along it the labels are distinct and the
vectors are independent within each type. -/
theorem exists_forall_injective_linearIndependent_of_step {J X V P T F : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [LinearOrder J] [WellFoundedLT J] (ty : J → T)
    (r : X → V) (p : X → P)
    (Q : ∀ j : J, (Set.Iio j → X) → X → Prop)
    (h_step : ∀ (j : J) (f : Set.Iio j → X),
      (∀ i : Set.Iio j, Q i (fun k : Set.Iio i.val ↦ f ⟨k, k.property.trans i.property⟩) (f i)) →
      Function.Injective (p ∘ f) →
      (∀ e : T, LinearIndependent F fun i : {i : Set.Iio j // ty i = e} ↦ r (f i)) →
      ∃ x : X, Q j f x ∧ (∀ i, p (f i) ≠ p x) ∧
        r x ∉ Submodule.span F (Set.range fun i : {i : Set.Iio j // ty i = ty j} ↦ r (f i))) :
    ∃ f : J → X, (∀ j : J, Q j (fun i : Set.Iio j ↦ f i) (f j)) ∧ Function.Injective (p ∘ f) ∧
      ∀ e : T, LinearIndependent F fun i : {i : J // ty i = e} ↦ r (f i) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨isEmptyElim, isEmptyElim, Function.injective_of_subsingleton _,
      fun _ ↦ linearIndependent_empty_type⟩
  -- an entry exists: apply the step at a minimal index, where there are no earlier entries
  have : Nonempty X := by
    obtain ⟨j₀, -, hj₀⟩ := wellFounded_lt.has_min (Set.univ : Set J) Set.univ_nonempty
    have : IsEmpty (Set.Iio j₀) := ⟨fun i ↦ hj₀ i trivial i.property⟩
    obtain ⟨x, -⟩ := h_step j₀ isEmptyElim isEmptyElim (Function.injective_of_subsingleton _)
      fun _ ↦ linearIndependent_empty_type
    exact ⟨x⟩
  obtain ⟨f, hf⟩ := exists_forall_of_forall_exists_Iio (fun j (g : Set.Iio j → X) x ↦
    Q j g x ∧ (∀ i, p (g i) ≠ p x) ∧
      r x ∉ Submodule.span F (Set.range fun i : {i : Set.Iio j // ty i = ty j} ↦ r (g i)))
    fun f j h_prev ↦ h_step j _ (fun i ↦ (h_prev i i.property).1)
      (Function.Injective.of_lt_imp_ne fun a b hab ↦ (h_prev b b.property).2.1 ⟨a, hab⟩)
      (linearIndependent_fiber_of_notMem_span (v := fun i : Set.Iio j ↦ r (f i)) (ty ·)
        fun i h ↦ (h_prev i i.property).2.2 (Submodule.span_mono (by
          rintro _ ⟨k, ⟨hk, ht⟩, rfl⟩
          exact ⟨⟨⟨k.val, hk⟩, ht⟩, rfl⟩) h))
  refine ⟨f, fun j ↦ (hf j).1, Function.Injective.of_lt_imp_ne fun a b hab ↦ (hf b).2.1 ⟨a, hab⟩,
    linearIndependent_fiber_of_notMem_span (v := fun i ↦ r (f i)) ty
      fun j h ↦ (hf j).2.2 (Submodule.span_mono ?_ h)⟩
  rintro _ ⟨i, ⟨hi, ht⟩, rfl⟩
  exact ⟨⟨⟨i, hi⟩, ht⟩, rfl⟩

end TauCeti
