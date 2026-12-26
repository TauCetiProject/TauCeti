/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The degenerate affine Hecke algebra

The degenerate affine Hecke algebra `H_n` of `GL_n` over a commutative ring `k` has commuting
polynomial generators `x r`, for `r : Fin n`, and generators `s i`, for `i : Fin (n - 1)`,
satisfying the Coxeter relations of the symmetric group. The two families are linked by
`s i * x (i + 1) = x i * s i + 1`, and `s i` commutes with every other `x r`.

Here the indices `i` and `i + 1` of `Fin n` attached to `i : Fin (n - 1)` are
`TauCeti.BraidGroup.strand i` and `TauCeti.BraidGroup.strandSucc i`.

## Main definitions

* `TauCeti.DegenerateAffineHeckeAlgebra k n`: the algebra, presented by generators and relations.
* `TauCeti.DegenerateAffineHeckeAlgebra.Relations`: the defining relations for two families of
  elements of a semiring.
* `TauCeti.DegenerateAffineHeckeAlgebra.lift`: the universal property.

## Main results

* `TauCeti.DegenerateAffineHeckeAlgebra.hom_ext`: algebra maps are determined by the generators.
* `TauCeti.DegenerateAffineHeckeAlgebra.s_mul_x_strand`: the other cross relation,
  `s i * x i = x (i + 1) * s i - 1`.
* `TauCeti.DegenerateAffineHeckeAlgebra.x_strandSucc_eq`: the recursion
  `x (i + 1) = s i * x i * s i + s i`.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov-Lauda algebras*,
  Section 3.1, for the presentation.
* R. Rouquier, *2-Kac-Moody algebras*, arXiv:0812.5023, Section 3.1.2.
* The quotient construction and the universal-property API are adapted from
  `TauCeti.NilHeckeAlgebra`, in `TauCeti.Algebra.NilHecke.Basic`.
-/

public section

noncomputable section

namespace TauCeti

open BraidGroup

namespace DegenerateAffineHeckeAlgebra

/-- The generators `s i` and `x r` of the degenerate affine Hecke algebra. -/
inductive Generator (n : ℕ)
  /-- The generator attached to the adjacent transposition of `i` and `i + 1`. -/
  | s : Fin (n - 1) → Generator n
  /-- The polynomial generator attached to `r`. -/
  | x : Fin n → Generator n

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The defining relations of the degenerate affine Hecke algebra: the `x r` commute, the `s i`
satisfy the Coxeter relations of the symmetric group, `s i` commutes with `x r` for `r` other than
`i` and `i + 1`, and `s i * x (i + 1) = x i * s i + 1`. -/
inductive Rel : FreeAlgebra k (Generator n) → FreeAlgebra k (Generator n) → Prop
  | x_comm (r t : Fin n) :
      Rel (FreeAlgebra.ι k (.x r) * FreeAlgebra.ι k (.x t))
        (FreeAlgebra.ι k (.x t) * FreeAlgebra.ι k (.x r))
  | s_mul_s (i : Fin (n - 1)) : Rel (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s i)) 1
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      Rel (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i))
        (FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j))
  | distant {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      Rel (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j))
        (FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i))
  | s_x_distant (i : Fin (n - 1)) (r : Fin n) (h₀ : r ≠ strand i) (h₁ : r ≠ strandSucc i) :
      Rel (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.x r))
        (FreeAlgebra.ι k (.x r) * FreeAlgebra.ι k (.s i))
  | s_x_succ (i : Fin (n - 1)) :
      Rel (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.x (strandSucc i)))
        (FreeAlgebra.ι k (.x (strand i)) * FreeAlgebra.ι k (.s i) + 1)

end DegenerateAffineHeckeAlgebra

/-- The degenerate affine Hecke algebra of `GL_n` over a commutative ring `k`, presented by
commuting generators `x r` and Coxeter generators `s i`, with `s i * x (i + 1) = x i * s i + 1` and
`s i` commuting with every other `x r`. -/
def DegenerateAffineHeckeAlgebra (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  RingQuot (DegenerateAffineHeckeAlgebra.Rel k n)

instance (k : Type*) [CommRing k] (n : ℕ) : Ring (DegenerateAffineHeckeAlgebra k n) :=
  inferInstanceAs (Ring (RingQuot (DegenerateAffineHeckeAlgebra.Rel k n)))

instance (k : Type*) [CommRing k] (n : ℕ) : Algebra k (DegenerateAffineHeckeAlgebra k n) :=
  inferInstanceAs (Algebra k (RingQuot (DegenerateAffineHeckeAlgebra.Rel k n)))

namespace DegenerateAffineHeckeAlgebra

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The quotient map from the free algebra on the generators. -/
def mkAlgHom : FreeAlgebra k (Generator n) →ₐ[k] DegenerateAffineHeckeAlgebra k n :=
  RingQuot.mkAlgHom k (Rel k n)

/-- The generator `s i`, attached to the adjacent transposition of `i` and `i + 1`. -/
def s (i : Fin (n - 1)) : DegenerateAffineHeckeAlgebra k n := mkAlgHom (FreeAlgebra.ι k (.s i))

/-- The polynomial generator `x r`. -/
def x (r : Fin n) : DegenerateAffineHeckeAlgebra k n := mkAlgHom (FreeAlgebra.ι k (.x r))

@[simp]
theorem mkAlgHom_ι_s (i : Fin (n - 1)) : mkAlgHom (FreeAlgebra.ι k (.s i)) = s (k := k) i :=
  (rfl)

@[simp]
theorem mkAlgHom_ι_x (r : Fin n) : mkAlgHom (FreeAlgebra.ι k (.x r)) = x (k := k) r :=
  (rfl)

/-- Every element of the degenerate affine Hecke algebra has a representative in the free
algebra. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom (k := k) (n := n)) :=
  RingQuot.mkAlgHom_surjective k _

/-- Defining relations become equalities in the presented algebra. -/
theorem mkAlgHom_rel {a b : FreeAlgebra k (Generator n)} (h : Rel k n a b) :
    mkAlgHom a = mkAlgHom b := RingQuot.mkAlgHom_rel k h

/-- The polynomial generators commute. -/
theorem commute_x (r t : Fin n) : Commute (x (k := k) r) (x t) := by
  simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_x] using mkAlgHom_rel (Rel.x_comm (k := k) r t)

/-- Each generator `s i` is an involution. -/
@[simp]
theorem s_mul_self (i : Fin (n - 1)) : s (k := k) i * s i = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι_s] using mkAlgHom_rel (Rel.s_mul_s (k := k) i)

/-- The generators `s i` and `s j` commute when `i` and `j` are at distance at least two. -/
theorem commute_s {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (s (k := k) i) (s j) := by
  rcases h with h | h
  · simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_s] using
      mkAlgHom_rel (Rel.distant (k := k) h)
  · simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_s] using
      (mkAlgHom_rel (Rel.distant (k := k) h)).symm

/-- The braid relation for neighbouring generators `s i` and `s j`. -/
theorem s_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    s (k := k) i * s j * s i = s j * s i * s j := by
  rcases h with h | h
  · simpa only [map_mul, mkAlgHom_ι_s] using mkAlgHom_rel (Rel.braid (k := k) h)
  · simpa only [map_mul, mkAlgHom_ι_s] using (mkAlgHom_rel (Rel.braid (k := k) h)).symm

/-- The generator `s i` commutes with `x r` when `r` is neither `i` nor `i + 1`. -/
theorem commute_s_x {i : Fin (n - 1)} {r : Fin n} (h₀ : r ≠ strand i) (h₁ : r ≠ strandSucc i) :
    Commute (s (k := k) i) (x r) := by
  simpa only [commute_iff_eq, map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (Rel.s_x_distant (k := k) i r h₀ h₁)

/-- The defining cross relation `s i * x (i + 1) = x i * s i + 1`. -/
theorem s_mul_x_strandSucc (i : Fin (n - 1)) :
    s (k := k) i * x (strandSucc i) = x (strand i) * s i + 1 := by
  simpa only [map_mul, map_add, map_one, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (Rel.s_x_succ (k := k) i)

/-- Each polynomial generator is obtained from the previous one by
`x (i + 1) = s i * x i * s i + s i`. -/
theorem x_strandSucc_eq (i : Fin (n - 1)) :
    x (k := k) (strandSucc i) = s i * x (strand i) * s i + s i := by
  calc x (k := k) (strandSucc i) = s i * (s i * x (strandSucc i)) := by
        rw [← mul_assoc, s_mul_self, one_mul]
    _ = s i * x (strand i) * s i + s i := by
        rw [s_mul_x_strandSucc, mul_add, mul_one, mul_assoc]

/-- The cross relation with `s i` on the right, `x (i + 1) * s i = s i * x i + 1`. -/
theorem x_strandSucc_mul_s (i : Fin (n - 1)) :
    x (k := k) (strandSucc i) * s i = s i * x (strand i) + 1 := by
  rw [x_strandSucc_eq, add_mul, mul_assoc, s_mul_self, mul_one]

/-- The cross relation for the first of the two variables, `s i * x i = x (i + 1) * s i - 1`. -/
theorem s_mul_x_strand (i : Fin (n - 1)) :
    s (k := k) i * x (strand i) = x (strandSucc i) * s i - 1 :=
  eq_sub_of_add_eq (x_strandSucc_mul_s i).symm

section UniversalProperty

variable {A : Type*} [Semiring A]

/-- Families `S` and `X` satisfying the relations of the degenerate affine Hecke algebra. These are
precisely the families that extend to an algebra map out of the presented algebra. -/
structure Relations (S : Fin (n - 1) → A) (X : Fin n → A) : Prop where
  /-- The polynomial generators commute. -/
  x_comm : ∀ r t, Commute (X r) (X t)
  /-- The Coxeter generators are involutions. -/
  s_mul_s : ∀ i, S i * S i = 1
  /-- Neighbouring Coxeter generators satisfy the braid relation. -/
  braid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → S i * S j * S i = S j * S i * S j
  /-- Distant Coxeter generators commute. -/
  distant : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j → Commute (S i) (S j)
  /-- A Coxeter generator commutes with the polynomial generators at the other indices. -/
  s_x_distant : ∀ {i : Fin (n - 1)} {r : Fin n}, r ≠ strand i → r ≠ strandSucc i →
    Commute (S i) (X r)
  /-- The cross relation. -/
  s_x_succ : ∀ i, S i * X (strandSucc i) = X (strand i) * S i + 1

/-- The canonical generators satisfy the defining relations. -/
theorem relations : Relations (s (k := k) (n := n)) x where
  x_comm := commute_x
  s_mul_s := s_mul_self
  braid h := s_braid (.inl h)
  distant h := commute_s (.inl h)
  s_x_distant := commute_s_x
  s_x_succ := s_mul_x_strandSucc

/-- The image of a family satisfying the relations under a ring homomorphism satisfies them. -/
theorem Relations.map {S : Fin (n - 1) → A} {X : Fin n → A} (h : Relations S X) {B : Type*}
    [Semiring B] (f : A →+* B) : Relations (fun i ↦ f (S i)) (fun r ↦ f (X r)) where
  x_comm r t := (h.x_comm r t).map f
  s_mul_s i := by simpa using congrArg f (h.s_mul_s i)
  braid hij := by simpa using congrArg f (h.braid hij)
  distant hij := (h.distant hij).map f
  s_x_distant h₀ h₁ := (h.s_x_distant h₀ h₁).map f
  s_x_succ i := by simpa using congrArg f (h.s_x_succ i)

variable [Algebra k A] {S : Fin (n - 1) → A} {X : Fin n → A}

/-- The universal map taking the generators to a family satisfying the defining relations. -/
def lift (S : Fin (n - 1) → A) (X : Fin n → A) (h : Relations S X) :
    DegenerateAffineHeckeAlgebra k n →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Generator.rec S X), by
    intro a b hab
    cases hab with
    | x_comm r t => simpa using (h.x_comm r t).eq
    | s_mul_s i => simpa using h.s_mul_s i
    | braid hij => simpa using h.braid hij
    | distant hij => simpa using (h.distant hij).eq
    | s_x_distant i r h₀ h₁ => simpa using (h.s_x_distant h₀ h₁).eq
    | s_x_succ i => simpa using h.s_x_succ i⟩

/-- The universal map takes each `s i` to its specified value. -/
@[simp]
theorem lift_s (h : Relations S X) (i : Fin (n - 1)) : lift S X h (s (k := k) i) = S i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The universal map takes each `x r` to its specified value. -/
@[simp]
theorem lift_x (h : Relations S X) (r : Fin n) : lift S X h (x (k := k) r) = X r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Algebra maps out of the degenerate affine Hecke algebra are determined by their values on the
generators. -/
@[ext high]
theorem hom_ext {f g : DegenerateAffineHeckeAlgebra k n →ₐ[k] A}
    (hs : ∀ i, f (s i) = g (s i)) (hx : ∀ r, f (x r) = g (x r)) : f = g :=
  RingQuot.ringQuot_ext' k f g <| FreeAlgebra.hom_ext <| funext <| Generator.rec hs hx

/-- The universal map is the unique algebra map with the specified generator values. -/
theorem lift_unique (h : Relations S X) (f : DegenerateAffineHeckeAlgebra k n →ₐ[k] A)
    (hs : ∀ i, f (s i) = S i) (hx : ∀ r, f (x r) = X r) : f = lift S X h :=
  hom_ext (fun i ↦ (hs i).trans (lift_s h i).symm) (fun r ↦ (hx r).trans (lift_x h r).symm)

end UniversalProperty

/-- The generators `s i` and `x r` generate the degenerate affine Hecke algebra. -/
theorem adjoin_range_s_union_range_x :
    Algebra.adjoin k (Set.range (s (k := k) (n := n)) ∪ Set.range x) = ⊤ := by
  have himage : mkAlgHom '' Set.range (FreeAlgebra.ι k) =
      Set.range (s (k := k) (n := n)) ∪ Set.range x := by
    ext z
    constructor
    · rintro ⟨_, ⟨i | r, rfl⟩, rfl⟩
      exacts [.inl ⟨i, rfl⟩, .inr ⟨r, rfl⟩]
    · rintro (⟨i, rfl⟩ | ⟨r, rfl⟩)
      exacts [⟨_, ⟨.s i, rfl⟩, mkAlgHom_ι_s i⟩, ⟨_, ⟨.x r, rfl⟩, mkAlgHom_ι_x r⟩]
  rw [← himage, Algebra.adjoin_image_eq_range _ (FreeAlgebra.adjoin_range_ι k _)]
  exact (AlgHom.range_eq_top _).mpr mkAlgHom_surjective

/-- Induction on the degenerate affine Hecke algebra: a property that holds for scalars and for the
generators, and is preserved by sums and products, holds everywhere. -/
@[elab_as_elim]
theorem induction_on {p : DegenerateAffineHeckeAlgebra k n → Prop}
    (z : DegenerateAffineHeckeAlgebra k n) (algebraMap : ∀ a : k, p (algebraMap k _ a))
    (s : ∀ i, p (s i)) (x : ∀ r, p (x r)) (add : ∀ a b, p a → p b → p (a + b))
    (mul : ∀ a b, p a → p b → p (a * b)) : p z := by
  have hz : z ∈ Algebra.adjoin k (Set.range (DegenerateAffineHeckeAlgebra.s (k := k) (n := n)) ∪
      Set.range DegenerateAffineHeckeAlgebra.x) := by
    rw [adjoin_range_s_union_range_x]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩ | ⟨r, rfl⟩
    exacts [s i, x r]
  | algebraMap a => exact algebraMap a
  | add a b _ _ ha hb => exact add a b ha hb
  | mul a b _ _ ha hb => exact mul a b ha hb

end DegenerateAffineHeckeAlgebra

end TauCeti
