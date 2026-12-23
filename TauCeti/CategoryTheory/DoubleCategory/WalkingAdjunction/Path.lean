/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Basic
public import TauCeti.Combinatorics.Quiver.Path.Power

/-!
# Paths of the walking adjunction

The generating quiver has two objects, `plus` and `minus`, and two arrows
`f : plus ⟶ minus` and `g : minus ⟶ plus`. Its free paths, rather than composites
modulo associativity, are the 1-cells used to present the walking adjunction.
This file concerns only these paths, not the generating unit and counit 2-cells.

Each of the four path types is indexed by the natural numbers: the endopaths are
`(fg)ⁿ` and `(gf)ⁿ`, and the other paths are `(fg)ⁿf` and `(gf)ⁿg`.
`pathEquiv` gives these classifications, and `normalPath_comp` computes all eight
possible concatenations. The index counts pairs of arrows; concatenating two odd
paths adds one extra pair. These indices give the object parameters in the simplex
models of the four hom-categories.

There is no generating endomorphism at either object, even though both have empty
paths. Consequently no horizontal representation can be put on a double category
with this horizontal generating quiver.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), Remark 3.3.8.
-/

public section

universe s v

namespace TauCeti.WalkingAdjunctionQuiver

open Quiver CategoryTheory

/-- The two objects of the generating quiver for an adjunction. -/
inductive Obj
  | plus
  | minus
  deriving DecidableEq

/-- The generating arrows, oriented along the left and right adjoint respectively. -/
inductive Arrow : Obj → Obj → Type
  | f : Arrow .plus .minus
  | g : Arrow .minus .plus

/-- The generating quiver with exactly the arrows `f` and `g`. -/
instance : Quiver Obj := ⟨Arrow⟩

/-- Neither object has a generating endomorphism. -/
instance (a : Obj) : IsEmpty (a ⟶ a) := ⟨fun e ↦ by cases a <;> cases e⟩

/-- A path with the endpoints of a generating arrow starts with that arrow. -/
theorem Arrow.exists_comp_eq {a b : Obj} (e : Arrow a b) (p : Path a b) :
    ∃ q : Path b b, (Path.nil.cons e).comp q = p := by
  have hab : a ≠ b := by cases e <;> decide
  have hp : p.length ≠ 0 := fun h ↦ hab (p.eq_of_length_zero h)
  obtain ⟨_, e', q, hpq, _⟩ := p.length_ne_zero_iff_eq_comp.mp hp
  cases e <;> cases e' <;> exact ⟨q, hpq.symm⟩

/-- Endopaths at `plus`: `n` successive copies of `f,g`. -/
def plusLoop (n : ℕ) : Path Obj.plus Obj.plus :=
  ((Path.nil.cons Arrow.f).cons Arrow.g).loopPow n

/-- Endopaths at `minus`: `n` successive copies of `g,f`. -/
def minusLoop (n : ℕ) : Path Obj.minus Obj.minus :=
  ((Path.nil.cons Arrow.g).cons Arrow.f).loopPow n

@[simp]
theorem plusLoop_zero : plusLoop 0 = .nil := by
  simp [plusLoop]

@[simp]
theorem plusLoop_succ (n : ℕ) :
    plusLoop (n + 1) = ((plusLoop n).cons Arrow.f).cons Arrow.g := by
  simp [plusLoop]

@[simp]
theorem minusLoop_zero : minusLoop 0 = .nil := by
  simp [minusLoop]

@[simp]
theorem minusLoop_succ (n : ℕ) :
    minusLoop (n + 1) = ((minusLoop n).cons Arrow.g).cons Arrow.f := by
  simp [minusLoop]

/-- The alternating path with `n` pairs of arrows and the indicated endpoints.
For distinct endpoints there is one additional final arrow. -/
def normalPath : (a b : Obj) → ℕ → Path a b
  | .plus, .plus, n => plusLoop n
  | .minus, .minus, n => minusLoop n
  | .plus, .minus, n => (plusLoop n).cons Arrow.f
  | .minus, .plus, n => (minusLoop n).cons Arrow.g

@[simp]
theorem normalPath_plus_plus (n : ℕ) : normalPath .plus .plus n = plusLoop n := (rfl)

@[simp]
theorem normalPath_minus_minus (n : ℕ) : normalPath .minus .minus n = minusLoop n := (rfl)

@[simp]
theorem normalPath_plus_minus (n : ℕ) :
    normalPath .plus .minus n = (plusLoop n).cons Arrow.f := (rfl)

@[simp]
theorem normalPath_minus_plus (n : ℕ) :
    normalPath .minus .plus n = (minusLoop n).cons Arrow.g := (rfl)

@[simp]
theorem length_plusLoop (n : ℕ) : (plusLoop n).length = 2 * n := by
  simp [plusLoop, Nat.mul_comm]

@[simp]
theorem length_minusLoop (n : ℕ) : (minusLoop n).length = 2 * n := by
  simp [minusLoop, Nat.mul_comm]

/-- The length records the number of pairs and whether the endpoints differ. -/
@[simp]
theorem length_normalPath (a b : Obj) (n : ℕ) :
    (normalPath a b n).length = 2 * n + if a = b then 0 else 1 := by
  cases a <;> cases b <;> simp [normalPath]

/-- A path changes objects once per arrow, so its length has prescribed parity. -/
theorem _root_.Quiver.Path.walkingAdjunction_length_mod_two {a b : Obj} (p : Path a b) :
    p.length % 2 = if a = b then 0 else 1 := by
  induction p with
  | nil => cases a <;> rfl
  | @cons b c p e ih =>
    cases e <;> cases a <;> simp_all <;> omega

/-- Paths with fixed endpoints are determined by their length. -/
theorem length_injective (a b : Obj) : Function.Injective (Path.length : Path a b → ℕ) := by
  intro p
  induction p with
  | nil =>
    intro q h
    exact (Path.eq_nil_of_length_zero q h.symm).symm
  | @cons b c p e ih =>
    intro q h
    cases q with
    | nil => simp at h
    | cons q e' =>
      cases e <;> cases e'
      all_goals
        congr 1
        exact ih (Nat.add_right_cancel h)

/-- Every path is its alternating normal form, with half its length as index. -/
theorem _root_.Quiver.Path.walkingAdjunction_normalPath_length_div_two
    {a b : Obj} (p : Path a b) :
    normalPath a b (p.length / 2) = p := by
  apply length_injective
  rw [length_normalPath, ← p.walkingAdjunction_length_mod_two]
  omega

/-- The four types of paths are each in bijection with `ℕ`. The index is half the
path length, and its inverse has the endpoint-dependent alternating form. -/
def pathEquiv (a b : Obj) : Path a b ≃ ℕ where
  toFun p := p.length / 2
  invFun := normalPath a b
  left_inv := Path.walkingAdjunction_normalPath_length_div_two
  right_inv n := by
    simp only [length_normalPath]
    cases a <;> cases b <;> simp <;> omega

theorem _root_.Quiver.Path.walkingAdjunction_pathEquiv_apply {a b : Obj} (p : Path a b) :
    pathEquiv a b p = p.length / 2 := (rfl)

@[simp]
theorem pathEquiv_symm_apply (a b : Obj) (n : ℕ) :
    (pathEquiv a b).symm n = normalPath a b n := (rfl)

@[simp]
theorem pathEquiv_normalPath (a b : Obj) (n : ℕ) :
    pathEquiv a b (normalPath a b n) = n := by
  simpa only [pathEquiv_symm_apply] using (pathEquiv a b).apply_symm_apply n

/-- Two odd paths form one extra pair on concatenation; in all other cases the
numbers of pairs simply add. This single formula covers all eight endpoint triples. -/
theorem normalPath_comp (a b c : Obj) (n m : ℕ) :
    (normalPath a b n).comp (normalPath b c m) =
      normalPath a c (n + m + if a = b ∨ b = c then 0 else 1) := by
  apply length_injective
  simp only [Path.length_comp, length_normalPath]
  cases a <;> cases b <;> cases c <;> simp <;> omega

/-- In normal-form coordinates, concatenation adds the indices and the carry
from two odd factors. -/
theorem _root_.Quiver.Path.walkingAdjunction_pathEquiv_comp
    {a b c : Obj} (p : Path a b) (q : Path b c) :
    pathEquiv a c (p.comp q) =
      pathEquiv a b p + pathEquiv b c q + if a = b ∨ b = c then 0 else 1 := by
  obtain ⟨n, rfl⟩ := (pathEquiv a b).symm.surjective p
  obtain ⟨m, rfl⟩ := (pathEquiv b c).symm.surjective q
  rw [pathEquiv_symm_apply, pathEquiv_symm_apply, normalPath_comp]
  simp only [pathEquiv_normalPath]

/-- Empty paths have index zero, even though no identity generator exists. -/
@[simp]
theorem pathEquiv_nil (a : Obj) : pathEquiv a a .nil = 0 := by
  simp [Path.walkingAdjunction_pathEquiv_apply]

/-- Both generating arrows have index zero in their respective off-diagonal path types. -/
@[simp]
theorem pathEquiv_toPath {a b : Obj} (e : a ⟶ b) : pathEquiv a b e.toPath = 0 := by
  simp [Path.walkingAdjunction_pathEquiv_apply]

/-- There is no horizontal representation with this generating quiver: a chosen
identity generator would have to be an endomorphism at `plus`. -/
instance {V : Category.{v} Obj}
    (D : StrictDoubleCategory.{s} Obj (pathCategory Obj inferInstance) V) :
    IsEmpty D.HorizontalRepresentation :=
  D.isEmpty_horizontalRepresentation_of_isEmpty_hom (Path.nil : Path Obj.plus Obj.plus)

/-- No double category with the walking-adjunction horizontal quiver is horizontally
representable: neither object has a generating endomorphism to represent its empty path. -/
theorem not_horizontallyRepresentable {V : Category.{v} Obj}
    (D : StrictDoubleCategory.{s} Obj (pathCategory Obj inferInstance) V) :
    ¬ D.HorizontallyRepresentable :=
  D.not_horizontallyRepresentable_of_isEmpty_hom (Path.nil : Path Obj.plus Obj.plus)

end TauCeti.WalkingAdjunctionQuiver
