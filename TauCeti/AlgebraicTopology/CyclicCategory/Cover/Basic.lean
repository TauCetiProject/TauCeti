/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
import Mathlib.Tactic.Ring

/-!
# Finite covers and edgewise subdivision of the cyclic category

There are two functors from the r-cyclic category to Connes' cyclic category. The projection
forgets a choice of lift, whereas subdivision multiplies the period by r. We construct both
from the paracyclic category. The projection is full and subdivision is faithful.

We count the elements of a fundamental domain by `a.len + 1`. The underlying map of integers
is unchanged by subdivision. The congruence also makes sense at r = 0, where it is equality.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Appendix B, in particular
  the subdivision functors preceding Proposition B.17.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ParacyclicCategory

/-- Congruence defining the r-cyclic category, translation by multiples of r periods. -/
def coverRel (r : ℕ) : HomRel ParacyclicCategory := fun ⦃_ b⦄ f g ↦
  ∃ k : ℤ, ∀ x, g x = f x + k * r * ((b.len : ℤ) + 1)

@[simp]
lemma coverRel_iff (r : ℕ) {a b : ParacyclicCategory} (f g : a ⟶ b) :
    coverRel r f g ↔ ∃ k : ℤ, ∀ x, g x = f x + k * r * ((b.len : ℤ) + 1) :=
  Iff.rfl

instance (r : ℕ) : Congruence (coverRel r) where
  equivalence :=
    { refl _ := ⟨0, by simp⟩
      symm := fun ⟨k, h⟩ ↦ ⟨-k, fun x ↦ by rw [h]; ring⟩
      trans := fun ⟨k, h⟩ ⟨l, h'⟩ ↦ ⟨k + l, fun x ↦ by rw [h', h]; ring⟩ }
  comp_left _ := fun ⟨k, h⟩ ↦ ⟨k, fun x ↦ by rw [comp_apply, comp_apply, h]⟩
  comp_right _ := fun ⟨k, h⟩ ↦ ⟨k, fun x ↦ by
    rw [comp_apply, comp_apply, h, map_add_mul_len]⟩

end ParacyclicCategory

/-- The r-cyclic category, the quotient of the paracyclic category by r periods. -/
abbrev CyclicCover (r : ℕ) : Type := CategoryTheory.Quotient (ParacyclicCategory.coverRel r)

namespace ParacyclicCategory

/-- Reduction of paracyclic morphisms modulo r periods. -/
abbrev toCover (r : ℕ) : ParacyclicCategory ⥤ CyclicCover r := Quotient.functor (coverRel r)

lemma toCover_map_eq_iff (r : ℕ) {a b : ParacyclicCategory} (f g : a ⟶ b) :
    (toCover r).map f = (toCover r).map g ↔
      ∃ k : ℤ, ∀ x, g x = f x + k * r * ((b.len : ℤ) + 1) :=
  Quotient.functor_map_eq_iff (coverRel r) f g

variable (r : ℕ) [NeZero r]

private lemma period (a : ParacyclicCategory) :
    ((↑(r * (a.len + 1) - 1) : ℤ) + 1) = r * ((a.len : ℤ) + 1) := by
  have : 1 ≤ r * (a.len + 1) := Nat.mul_pos (NeZero.pos r) a.len.succ_pos
  rw [Nat.cast_sub this]
  push_cast
  ring

/-- The r-fold subdivision of a paracyclic ordinal enlarges its fundamental domain while
keeping the same monotone maps on the integers. -/
@[expose]
def subdivision : ParacyclicCategory ⥤ ParacyclicCategory where
  obj a := mk (r * (a.len + 1) - 1)
  map {a b} f :=
    { toAddConstMap := ⟨f, fun x ↦ by
        change f (x + ((↑(r * (a.len + 1) - 1) : ℤ) + 1)) =
          f x + ((↑(r * (b.len + 1) - 1) : ℤ) + 1)
        rw [period, period, map_add_mul_len]⟩
      monotone := f.monotone }
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

@[simp]
lemma subdivision_obj_len_succ (a : ParacyclicCategory) :
    ((subdivision r).obj a).len + 1 = r * (a.len + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos r) a.len.succ_pos)

@[simp]
lemma subdivision_map_apply {a b : ParacyclicCategory} (f : a ⟶ b) (x : ℤ) :
    (subdivision r).map f x = f x := rfl

instance : (subdivision r).Faithful where
  map_injective {a b} _ _ h :=
    hom_ext fun x ↦ congrArg (fun k : (subdivision r).obj a ⟶ (subdivision r).obj b ↦ k x) h

/-- Passage to the cyclic category after subdivision kills exactly the r-period translations. -/
lemma toCyclic_map_subdivision_eq_iff {a b : ParacyclicCategory} (f g : a ⟶ b) :
    toCyclic.map ((subdivision r).map f) = toCyclic.map ((subdivision r).map g) ↔
      (toCover r).map f = (toCover r).map g := by
  rw [toCyclic_map_eq_iff, toCover_map_eq_iff]
  have hs : ((((subdivision r).obj b).len : ℤ) + 1) = r * ((b.len : ℤ) + 1) := period r b
  simp only [subdivision_map_apply, hs, mul_assoc]

end ParacyclicCategory

namespace CyclicCover

open ParacyclicCategory

variable (r : ℕ)

/-- The ordinal with n + 1 elements in one period of the r-cyclic category. -/
@[expose]
def mk (n : ℕ) : CyclicCover r := (toCover r).obj (.mk n)

/-- Projection to the cyclic category, reducing the lift modulo one period. -/
@[expose]
def projection : CyclicCover r ⥤ CyclicCategory :=
  CategoryTheory.Quotient.lift (coverRel r) toCyclic fun _ _ f g h ↦ by
    obtain ⟨k, hk⟩ := (coverRel_iff r f g).1 h
    exact (toCyclic_map_eq_iff f g).2 ⟨k * r, hk⟩

@[simp]
lemma projection_map_toCover_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    (projection r).map ((toCover r).map f) = toCyclic.map f := rfl

instance : (projection r).Full where
  map_surjective {a b} f := by
    obtain ⟨g, rfl⟩ := toCyclic.map_surjective (X := a.as) (Y := b.as) f
    exact ⟨(toCover r).map g, rfl⟩

/-- Inclusion of simplex maps using their canonical periodic extension. -/
@[expose]
def fromSimplex : SimplexCategory ⥤ CyclicCover r :=
  ParacyclicCategory.fromSimplex ⋙ toCover r

@[simp]
lemma fromSimplex_obj_as_len (a : SimplexCategory) : ((fromSimplex r).obj a).as.len = a.len :=
  rfl

@[simp]
lemma toCover_map_fromSimplex_map {a b : SimplexCategory} (f : a ⟶ b) :
    (toCover r).map (ParacyclicCategory.fromSimplex.map f) = (fromSimplex r).map f := rfl

@[simp]
lemma fromSimplex_comp_projection :
    fromSimplex r ⋙ projection r = CyclicCategory.fromSimplex := rfl

instance : (fromSimplex r).Faithful where
  map_injective {_ _} _ _ h :=
    CyclicCategory.fromSimplex.map_injective (congrArg (projection r).map h)

variable [NeZero r]

/-- Edgewise subdivision from the r-cyclic category to the cyclic category. -/
@[expose]
def subdivision : CyclicCover r ⥤ CyclicCategory :=
  CategoryTheory.Quotient.lift (coverRel r) (ParacyclicCategory.subdivision r ⋙ toCyclic)
    fun _ _ f g h ↦ (toCyclic_map_subdivision_eq_iff r f g).2 (CategoryTheory.Quotient.sound _ h)

@[simp]
lemma subdivision_map_toCover_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    (subdivision r).map ((toCover r).map f) =
      toCyclic.map ((ParacyclicCategory.subdivision r).map f) := rfl

instance : (subdivision r).Faithful where
  map_injective := by
    rintro ⟨a⟩ ⟨b⟩ ⟨f⟩ ⟨g⟩ h
    exact (toCyclic_map_subdivision_eq_iff r f g).1 h

end CyclicCover

end TauCeti
