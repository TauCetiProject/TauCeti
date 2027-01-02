/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Basic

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

/-- The r-cyclic category, the quotient of the paracyclic category by r periods. -/
abbrev CyclicCover (r : ℕ) : Type := CategoryTheory.Quotient (ParacyclicCategory.coverRel r)

namespace ParacyclicCategory

/-- Reduction of paracyclic morphisms modulo r periods. -/
abbrev toCover (r : ℕ) : ParacyclicCategory ⥤ CyclicCover r := Quotient.functor (coverRel r)

lemma toCover_map_eq_iff (r : ℕ) {a b : ParacyclicCategory} (f g : a ⟶ b) :
    (toCover r).map f = (toCover r).map g ↔
      ∃ k : ℤ, ∀ x, g x = f x + k * r * ((b.len : ℤ) + 1) :=
  (Quotient.functor_map_eq_iff (coverRel r) f g).trans (coverRel_iff r f g)

variable (r : ℕ) [NeZero r]

private lemma period (a : ParacyclicCategory) :
    ((↑(r * (a.len + 1) - 1) : ℤ) + 1) = r * ((a.len : ℤ) + 1) := by
  exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos r) a.len.succ_pos)

/-- A paracyclic map is compatible with the enlarged periods of the subdivided ordinals. -/
private lemma map_add_period {a b : ParacyclicCategory} (f : a ⟶ b) (x : ℤ) :
    f (x + ((↑(r * (a.len + 1) - 1) : ℤ) + 1)) = f x + ((↑(r * (b.len + 1) - 1) : ℤ) + 1) := by
  rw [period, period, map_add_mul_len]

/-- The r-fold subdivision of a paracyclic ordinal enlarges its fundamental domain while
keeping the same monotone maps on the integers. -/
@[expose]
def subdivision : ParacyclicCategory ⥤ ParacyclicCategory where
  obj a := mk (r * (a.len + 1) - 1)
  map {a b} f :=
    -- The exposed body cannot name a private lemma outside a proof block.
    { toAddConstMap := ⟨f, fun x ↦ by exact map_add_period r f x⟩
      monotone := f.monotone }
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

@[simp]
lemma subdivision_obj_mk (n : ℕ) : (subdivision r).obj (mk n) = mk (r * (n + 1) - 1) := rfl

@[simp↓]
lemma subdivision_obj_len_succ (a : ParacyclicCategory) :
    ((subdivision r).obj a).len + 1 = r * (a.len + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos r) a.len.succ_pos)

@[simp]
lemma subdivision_map_apply {a b : ParacyclicCategory} (f : a ⟶ b) (x : ℤ) :
    (subdivision r).map f x = f x := rfl

/-- Subdivision keeps a power of the cyclic operator, now read on the enlarged ordinal. -/
@[simp]
lemma subdivision_map_τZPow (n : ℕ) (j : ℤ) :
    (subdivision r).map (τZPow n j) = τZPow (r * (n + 1) - 1) j :=
  hom_ext fun x ↦ (subdivision_map_apply r (τZPow n j) x).trans
    ((τZPow_apply n j x).trans (τZPow_apply _ j x).symm)

instance : (subdivision r).Faithful where
  map_injective {a b} _ _ h :=
    hom_ext fun x ↦ congrArg (fun k : (subdivision r).obj a ⟶ (subdivision r).obj b ↦ k x) h

/-- Passage to the cyclic category after subdivision kills exactly the r-period translations. -/
lemma toCyclic_map_subdivision_map_eq_iff {a b : ParacyclicCategory} (f g : a ⟶ b) :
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

@[simp]
lemma mk_as_len (n : ℕ) : (mk r n).as.len = n := rfl

/-- Projection to the cyclic category, reducing the lift modulo one period. -/
@[expose]
def projection : CyclicCover r ⥤ CyclicCategory :=
  CategoryTheory.Quotient.lift (coverRel r) toCyclic fun _ _ f g h ↦ by
    obtain ⟨k, hk⟩ := (coverRel_iff r f g).1 h
    exact (toCyclic_map_eq_iff f g).2 ⟨k * r, hk⟩

@[simp]
lemma projection_obj_mk (n : ℕ) : (projection r).obj (mk r n) = CyclicCategory.mk n := rfl

@[simp]
lemma projection_obj_len (a : CyclicCover r) : ((projection r).obj a).len = a.as.len := rfl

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
lemma fromSimplex_obj_mk (n : ℕ) : (fromSimplex r).obj (SimplexCategory.mk n) = mk r n := rfl

@[simp]
lemma fromSimplex_obj_as_len (a : SimplexCategory) : ((fromSimplex r).obj a).as.len = a.len :=
  rfl

@[simp]
lemma toCover_obj_fromSimplex_obj (a : SimplexCategory) :
    (toCover r).obj (ParacyclicCategory.fromSimplex.obj a) = (fromSimplex r).obj a := rfl

@[simp]
lemma toCover_map_fromSimplex_map {a b : SimplexCategory} (f : a ⟶ b) :
    (toCover r).map (ParacyclicCategory.fromSimplex.map f) = (fromSimplex r).map f := rfl

@[simp]
lemma fromSimplex_comp_projection :
    fromSimplex r ⋙ projection r = CyclicCategory.fromSimplex := rfl

@[simp]
lemma projection_obj_fromSimplex_obj (a : SimplexCategory) :
    (projection r).obj ((fromSimplex r).obj a) = CyclicCategory.fromSimplex.obj a := rfl

@[simp]
lemma projection_map_fromSimplex_map {a b : SimplexCategory} (f : a ⟶ b) :
    (projection r).map ((fromSimplex r).map f) = CyclicCategory.fromSimplex.map f := rfl

instance : (fromSimplex r).Faithful where
  map_injective {_ _} _ _ h :=
    CyclicCategory.fromSimplex.map_injective (congrArg (projection r).map h)

variable [NeZero r]

/-- Edgewise subdivision from the r-cyclic category to the cyclic category. -/
@[expose]
def subdivision : CyclicCover r ⥤ CyclicCategory :=
  CategoryTheory.Quotient.lift (coverRel r) (ParacyclicCategory.subdivision r ⋙ toCyclic)
    fun _ _ f g h ↦
      (toCyclic_map_subdivision_map_eq_iff r f g).2 (CategoryTheory.Quotient.sound _ h)

/-- Subdivision sends the ordinal of length `n` to the ordinal of length `r * (n + 1) - 1`. -/
@[simp]
lemma subdivision_obj_mk (n : ℕ) :
    (subdivision r).obj (mk r n) = CyclicCategory.mk (r * (n + 1) - 1) := rfl

@[simp↓]
lemma subdivision_obj_len_succ (a : CyclicCover r) :
    ((subdivision r).obj a).len + 1 = r * (a.as.len + 1) :=
  ParacyclicCategory.subdivision_obj_len_succ r a.as

@[simp]
lemma subdivision_map_toCover_map {a b : ParacyclicCategory} (f : a ⟶ b) :
    (subdivision r).map ((toCover r).map f) =
      toCyclic.map ((ParacyclicCategory.subdivision r).map f) := rfl

instance : (subdivision r).Faithful where
  map_injective := by
    rintro ⟨a⟩ ⟨b⟩ ⟨f⟩ ⟨g⟩ h
    exact (toCyclic_map_subdivision_map_eq_iff r f g).1 h

end CyclicCover

end TauCeti
