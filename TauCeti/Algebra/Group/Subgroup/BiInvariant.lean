/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Bi-invariant functions

For a subgroup `K` of a group `G`, a function `f` on `G` is `K`-bi-invariant
(`Subgroup.BiInvariant`) if `f (a * x * b) = f x` for all `a b ∈ K`. Every function is
bi-invariant for the trivial subgroup, and the functions bi-invariant for the full subgroup are
the constants.

For a subgroup `H` of a group `G`, a function on `H × (ι → G)` that is invariant under
`(h, t) ↦ (a * h * b, a * t * b)` for `a b : H` is determined by its values on
`{1} × (ι → G)`. These values form a function on `ι → G` that is invariant under simultaneous
conjugation by `H`. This file records that the two sets of functions are in bijection.

## Main results

* `Subgroup.BiInvariant`: invariance under left and right translation by `K`.
* `Subgroup.biInvariant_iff_forall_mul_eq`: the two one-sided invariances.
* `Subgroup.BiInvariant.eq_of_mem_doubleCoset`: a bi-invariant function is constant on double
  cosets.
* `Subgroup.biInvariant_bot`, `Subgroup.biInvariant_top_iff`: the trivial and the full subgroup.
* `Subgroup.BiInvariant.comp_eq_of_forall_mem_doubleCoset`: a map sending every `x` into its
  double coset `K x K` fixes every bi-invariant function.
* `Subgroup.biInvariant_sum_sum_mul_mul`: for a finite subgroup `K`, the sum of the translates
  `x ↦ F (l * x * l')` over `l, l' ∈ K` is `K`-bi-invariant.
* `Subgroup.tupleBiInvariantFunctions`: the functions on `H × (ι → G)` invariant under diagonal
  left and right multiplication by `H`.
* `Subgroup.tupleConjInvariantFunctions`: the functions on `ι → G` invariant under simultaneous
  conjugation by `H`.
* `Subgroup.tupleBiInvariantEquivTupleConjInvariant`: restriction to `{1} × (ι → G)` is a
  bijection from the first set onto the second.
* `Subgroup.apply_eq_apply_one_of_mem_tupleBiInvariantFunctions`: the value of a bi-invariant
  function at `(h, t)` is its value at `(1, h⁻¹ * t)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

namespace Subgroup

section BiInvariant

variable {k G : Type*} [Group G]

/-- A function is `K`-bi-invariant if it is invariant under left and right translation by
elements of `K`. -/
def BiInvariant (K : Subgroup G) (f : G → k) : Prop :=
  ∀ a b : K, ∀ x : G, f (a * x * b) = f x

/-- The defining property of `Subgroup.BiInvariant`. -/
theorem biInvariant_iff {K : Subgroup G} {f : G → k} :
    K.BiInvariant f ↔ ∀ a b : K, ∀ x : G, f (a * x * b) = f x :=
  Iff.rfl

variable {K : Subgroup G} {f : G → k}

/-- A bi-invariant function is left `K`-invariant. -/
theorem BiInvariant.mul_left (hf : K.BiInvariant f) (x : G) {a : G} (ha : a ∈ K) :
    f (a * x) = f x := by
  simpa using hf ⟨a, ha⟩ 1 x

/-- A bi-invariant function is right `K`-invariant. -/
theorem BiInvariant.mul_right (hf : K.BiInvariant f) (x : G) {b : G} (hb : b ∈ K) :
    f (x * b) = f x := by
  simpa using hf 1 ⟨b, hb⟩ x

/-- A function is bi-invariant exactly when it is invariant under left translation and under right
translation. -/
theorem biInvariant_iff_forall_mul_eq :
    K.BiInvariant f ↔ ∀ u ∈ K, ∀ x, f (u * x) = f x ∧ f (x * u) = f x :=
  ⟨fun hf _ hu x ↦ ⟨hf.mul_left x hu, hf.mul_right x hu⟩, fun hf a b x ↦ by
    rw [(hf b b.property _).2, (hf a a.property x).1]⟩

/-- A bi-invariant function is constant on double cosets. -/
theorem BiInvariant.eq_of_mem_doubleCoset (hf : K.BiInvariant f) {x y : G}
    (h : x ∈ DoubleCoset.doubleCoset y K K) : f x = f y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.1 h
  exact hf ⟨a, ha⟩ ⟨b, hb⟩ y

/-- Every function is bi-invariant for the trivial subgroup. -/
@[simp] theorem biInvariant_bot (f : G → k) : (⊥ : Subgroup G).BiInvariant f := fun a b x => by
  rw [(mem_bot.1 a.property : (a : G) = 1), (mem_bot.1 b.property : (b : G) = 1), one_mul,
    mul_one]

/-- The functions that are bi-invariant for the full subgroup are the constant functions. -/
@[simp] theorem biInvariant_top_iff : (⊤ : Subgroup G).BiInvariant f ↔ ∀ x, f x = f 1 := by
  refine ⟨fun hf x => by simpa using hf.mul_right 1 (mem_top x), fun hf _ _ x => ?_⟩
  rw [hf, hf x]

/-- If `σ` maps every element `x` into its double coset `K x K`, then `f ∘ σ = f` for every
`K`-bi-invariant function `f`. -/
theorem BiInvariant.comp_eq_of_forall_mem_doubleCoset {σ : G → G}
    (hσK : ∀ x, ∃ k₁ ∈ K, ∃ k₂ ∈ K, σ x = k₁ * x * k₂) (hf : K.BiInvariant f) :
    (fun y ↦ f (σ y)) = f := funext fun y ↦ by
  obtain ⟨k₁, hk₁, k₂, hk₂, hy⟩ := hσK y
  rw [hy, hf.mul_right _ hk₂, hf.mul_left _ hk₁]

/-- For a finite subgroup `K` and any function `F` on `G`, the sum of the translates
`x ↦ ∑_{l, l' ∈ K} F (l * x * l')` is `K`-bi-invariant. -/
theorem biInvariant_sum_sum_mul_mul {M : Type*} [AddCommMonoid M] [Fintype K] (F : G → M) :
    K.BiInvariant fun x ↦ ∑ l : K, ∑ l' : K, F (l * x * l') := fun a b x ↦
  -- Translating by `a` and `b` reindexes the two sums over `K`.
  Fintype.sum_equiv (Equiv.mulRight a) _ _ fun l ↦
    Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun l' ↦ by simp [mul_assoc]

end BiInvariant

variable {G : Type*} [Group G] (H : Subgroup G) (ι X : Type*)

/-- The functions `f : H × (ι → G) → X` with `f (a * h * b, a * t * b) = f (h, t)`
for all `a b h : H` and `t : ι → G`, where `a` and `b` act on each coordinate of `t`. -/
def tupleBiInvariantFunctions : Set (H × (ι → G) → X) :=
  {f | ∀ (a b h : H) (t : ι → G),
    f (a * h * b, fun i => (a : G) * t i * (b : G)) = f (h, t)}

/-- The functions `F : (ι → G) → X` with `F (c * t * c⁻¹) = F t` for all `c : H` and
`t : ι → G`, where `c` conjugates each coordinate of `t`. -/
def tupleConjInvariantFunctions : Set ((ι → G) → X) :=
  {F | ∀ (c : H) (t : ι → G), F (fun i => (c : G) * t i * (c : G)⁻¹) = F t}

variable {H ι X}

theorem mem_tupleBiInvariantFunctions_iff {f : H × (ι → G) → X} :
    f ∈ H.tupleBiInvariantFunctions ι X ↔ ∀ (a b h : H) (t : ι → G),
      f (a * h * b, fun i => (a : G) * t i * (b : G)) = f (h, t) :=
  (Iff.rfl)

theorem mem_tupleConjInvariantFunctions_iff {F : (ι → G) → X} :
    F ∈ H.tupleConjInvariantFunctions ι X ↔ ∀ (c : H) (t : ι → G),
      F (fun i => (c : G) * t i * (c : G)⁻¹) = F t :=
  (Iff.rfl)

/-- A bi-invariant function on `H × (ι → G)` is determined by its values on `{1} × (ι → G)`:
its value at `(h, t)` is its value at `(1, h⁻¹ * t)`. -/
theorem apply_eq_apply_one_of_mem_tupleBiInvariantFunctions {f : H × (ι → G) → X}
    (hf : f ∈ H.tupleBiInvariantFunctions ι X) (h : H) (t : ι → G) :
    f (h, t) = f (1, fun i => (h : G)⁻¹ * t i) := by
  simpa using (mem_tupleBiInvariantFunctions_iff.1 hf h⁻¹ 1 h t).symm

variable (H ι X)

/-- A bi-invariant function on `H × (ι → G)` is the same as a function on `ι → G`
that is invariant under simultaneous conjugation by `H`. The forward map restricts to
`{1} × (ι → G)`. The backward map sends `F` to `(h, t) ↦ F (h⁻¹ * t)`. -/
def tupleBiInvariantEquivTupleConjInvariant :
    H.tupleBiInvariantFunctions ι X ≃ H.tupleConjInvariantFunctions ι X where
  toFun f := ⟨fun t => f.val (1, t), mem_tupleConjInvariantFunctions_iff.2 fun c t => by
    have h := mem_tupleBiInvariantFunctions_iff.1 f.property c c⁻¹ 1 t
    simpa using h⟩
  invFun F := ⟨fun p => F.val (fun i => (p.1 : G)⁻¹ * p.2 i),
    mem_tupleBiInvariantFunctions_iff.2 fun a b h t => by
      have key := mem_tupleConjInvariantFunctions_iff.1 F.property b⁻¹ (fun i => (h : G)⁻¹ * t i)
      refine Eq.trans (congrArg F.val ?_) key
      funext i
      simp [mul_assoc]⟩
  left_inv f := by
    refine Subtype.ext (funext fun p => ?_)
    obtain ⟨h, t⟩ := p
    exact (apply_eq_apply_one_of_mem_tupleBiInvariantFunctions f.property h t).symm
  right_inv F := by
    refine Subtype.ext (funext fun t => ?_)
    simp

@[simp] theorem tupleBiInvariantEquivTupleConjInvariant_apply_coe
    (f : H.tupleBiInvariantFunctions ι X) (t : ι → G) :
    (H.tupleBiInvariantEquivTupleConjInvariant ι X f).val t = f.val (1, t) :=
  (rfl)

@[simp] theorem tupleBiInvariantEquivTupleConjInvariant_symm_apply_coe
    (F : H.tupleConjInvariantFunctions ι X) (h : H) (t : ι → G) :
    ((H.tupleBiInvariantEquivTupleConjInvariant ι X).symm F).val (h, t) =
      F.val (fun i => (h : G)⁻¹ * t i) :=
  (rfl)

end Subgroup
