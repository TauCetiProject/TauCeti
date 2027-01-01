/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
import TauCeti.AlgebraicGeometry.Birational.Composition

/-!
# Iterates of a dominant rational self-map

A rational map can be composed with another one only after a dominant one, so the iterates of a
rational self-map `f : X ⤏ X` of an irreducible scheme are defined when `f` is dominant. They are
`f^0 = id` and `f^{n+1} = f^n ∘ f`; in Mathlib's order of composition, where `f.comp g` applies
`f` first, this is `f.iterate (n + 1) = f.comp (f.iterate n)`. Every iterate is dominant.

Composition of rational maps out of an irreducible scheme is associative, so `f^{m+n} = f^n ∘ f^m`,
and in particular `f^{n+1} = f ∘ f^n`. An `S`-rational map has `S`-rational iterates.

If `f` is defined everywhere, so are its iterates. For `X` reduced and separated, `f` is then the
rational map of a morphism `φ : X ⟶ X`, and `f^n` is the rational map of `φ^n`. A single iterate
`f^n` with `n ≥ 2` can be defined everywhere although `f` is not: the square of the Cremona map of
the plane is the identity, but the Cremona map has base points.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.iterate`: the `n`-th iterate `f^n` of a dominant rational
  self-map `f`.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.isDominant_iterate`: every iterate is dominant.
* `AlgebraicGeometry.Scheme.RationalMap.iterate_add`: `f^{m+n} = f^n ∘ f^m`.
* `AlgebraicGeometry.Scheme.RationalMap.iterate_succ'`: `f^{n+1} = f ∘ f^n`.
* `AlgebraicGeometry.Scheme.RationalMap.isOver_iterate`: the iterates of an `S`-rational map are
  `S`-rational.
* `AlgebraicGeometry.Scheme.RationalMap.iterate_id`: the iterates of the identity.
* `AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_iterate`: `e(f^n) = e(f)^n`.
* `AlgebraicGeometry.Scheme.Hom.iterate_toRationalMap`: the iterates of the rational map of a
  dominant morphism `φ : X ⟶ X` are the rational maps of the powers of `φ`.
* `AlgebraicGeometry.Scheme.RationalMap.domain_iterate_eq_top`: the iterates of a rational map
  defined everywhere are defined everywhere.
* `AlgebraicGeometry.Scheme.RationalMap.toHom_iterate`: for `X` reduced and separated, the morphism
  of `f^n` is the `n`-th power of the morphism of `f`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X : Scheme.{u}}

variable [IrreducibleSpace X] (f : X ⤏ X) [f.IsDominant]

/-- The `n`-th iterate `f^n` of a dominant rational self-map `f : X ⤏ X`: `f^0 = id` and
`f^{n+1} = f^n ∘ f`, which in Mathlib's order of composition is `f.comp (f.iterate n)`. -/
noncomputable def iterate : ℕ → (X ⤏ X)
  | 0 => RationalMap.id X
  | n + 1 => f.comp (iterate n)

@[simp]
theorem iterate_zero : f.iterate 0 = RationalMap.id X := (rfl)

theorem iterate_succ (n : ℕ) : f.iterate (n + 1) = f.comp (f.iterate n) := (rfl)

/-- Every iterate of a dominant rational self-map is dominant. -/
instance isDominant_iterate (n : ℕ) : (f.iterate n).IsDominant := by
  induction n with
  | zero => rw [iterate_zero]; infer_instance
  | succ n ih => rw [iterate_succ]; infer_instance

@[simp]
theorem iterate_one : f.iterate 1 = f := by
  rw [iterate_succ, iterate_zero, comp_id]

/-- **Iterates add.** `f^{m+n} = f^n ∘ f^m`, that is
`f.iterate (m + n) = (f.iterate m).comp (f.iterate n)`. -/
theorem iterate_add (m n : ℕ) : f.iterate (m + n) = (f.iterate m).comp (f.iterate n) := by
  induction m with
  | zero => simp only [Nat.zero_add, iterate_zero, id_comp]
  | succ m ih => simp only [Nat.add_right_comm, iterate_succ, ih, comp_assoc]

/-- `f^{n+1} = f ∘ f^n`, that is `f.iterate (n + 1) = (f.iterate n).comp f`. -/
theorem iterate_succ' (n : ℕ) : f.iterate (n + 1) = (f.iterate n).comp f := by
  rw [iterate_add, iterate_one]

/-- **The iterates of an `S`-rational map are `S`-rational.** -/
instance isOver_iterate {S : Scheme.{u}} (sX : X ⟶ S) [f.IsOver sX sX] (n : ℕ) :
    (f.iterate n).IsOver sX sX := by
  induction n with
  | zero =>
    have := Hom.isOver_toPartialMap (Category.id_comp sX)
    rw [iterate_zero, RationalMap.id]
    infer_instance
  | succ n ih => rw [iterate_succ]; exact isOver_comp f inferInstance _ ih

/-- The iterates of the identity are the identity. -/
@[simp]
theorem iterate_id (n : ℕ) : (RationalMap.id X).iterate n = RationalMap.id X := by
  induction n with
  | zero => rw [iterate_zero]
  | succ n ih => rw [iterate_succ, ih, id_comp]

/-- If a dominant rational self-map is defined everywhere, so are its iterates. -/
theorem domain_iterate_eq_top {f : X ⤏ X} [f.IsDominant] (hf : f.domain = ⊤) (n : ℕ) :
    (f.iterate n).domain = ⊤ := by
  induction n with
  | zero => rw [iterate_zero, Hom.domain_toRationalMap]
  | succ n ih => rw [iterate_succ, domain_comp_eq_top hf ih]

/-- **The topological degree of an iterate** of a dominant rational self-map of an integral scheme
is `e(f^n) = e(f)^n`. -/
@[simp]
theorem topologicalDegree_iterate {X : Scheme.{u}} [IsIntegral X] (f : X ⤏ X) [f.IsDominant]
    (n : ℕ) : (f.iterate n).topologicalDegree = f.topologicalDegree ^ n := by
  induction n with
  | zero => rw [topologicalDegree_congr f.iterate_zero, topologicalDegree_id, pow_zero]
  | succ n ih =>
    rw [topologicalDegree_congr (f.iterate_succ n), topologicalDegree_comp, ih, pow_succ']

end AlgebraicGeometry.Scheme.RationalMap

namespace AlgebraicGeometry.Scheme

/-- **Iterates of a morphism.** The iterates of the rational map of a dominant morphism `φ : X ⟶ X`
are the rational maps of the powers of `φ`. -/
theorem Hom.iterate_toRationalMap {X : Scheme.{u}} [IrreducibleSpace X] (φ : X ⟶ X) [IsDominant φ]
    (n : ℕ) : φ.toRationalMap.iterate n = Hom.toRationalMap (End.of φ ^ n).asHom := by
  induction n with
  | zero => rw [RationalMap.iterate_zero, pow_zero, End.one_asHom]
  | succ n ih =>
    rw [RationalMap.iterate_succ, ih, ← Hom.toRationalMap_comp, pow_succ, End.mul_asHom]

/-- **Iterates of a rational map defined everywhere.** The morphism of the `n`-th iterate of a
dominant rational self-map defined everywhere is the `n`-th power of its morphism. -/
@[simp]
theorem RationalMap.toHom_iterate {X : Scheme.{u}} [IrreducibleSpace X] [IsReduced X]
    [X.IsSeparated] {f : X ⤏ X} [f.IsDominant] (hf : f.domain = ⊤) (n : ℕ) :
    (f.iterate n).toHom (domain_iterate_eq_top hf n) = (End.of (f.toHom hf) ^ n).asHom := by
  obtain ⟨φ, rfl⟩ := f.domain_eq_top_iff.mp hf
  have : IsDominant φ := φ.isDominant_toRationalMap_iff.mp ‹_›
  rw [toHom_eq_iff, φ.iterate_toRationalMap, φ.toHom_toRationalMap]

end AlgebraicGeometry.Scheme
