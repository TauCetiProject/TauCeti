/-
Copyright (c) 2026 Fedor K. Popov and Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Poisson vertex algebras in nonnegative-mode form

Over a commutative ℚ-algebra the locally finite modes `a_(n)b` encode the polynomial
lambda bracket by the coefficient convention `a_(n)b / n!`. The structure records
locality, both translation laws, skew-symmetry, Jacobi, and the Leibniz rule.

`TauCeti.PoissonBracket` records an ordinary Poisson bracket; the present structure
retains translation and every nonnegative mode. It supplies the shared API needed
by TauCetiRoadmap/VertexOperatorAlgebrasAndTensorCategories, §4.0c and §4.0d, for
the associated graded of the Li filtration and the arc-algebra PVA extension.
It does not construct the Li filtration, its associated graded, or the arc PVA.
-/

/-!
Modified port of VOA/Maintained/Foundations/Commutative/PoissonVertexAlgebra.lean
in jcguu95/Lean_VOA,
commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. The source authors are Fedor K. Popov
and Leonardo Rastelli. See their *Vertex Operator Algebras in Lean*, v1.1,
Definition 20.12, printed pages 1040–1041. This contribution was aided by Muse Spark
and Codex; Claude also assisted.
-/

public section

namespace TauCeti
open scoped BigOperators

/-- A Poisson vertex algebra over a commutative ℚ-algebra, expressed by its nonnegative products.
The translation derivation and the products are independent data; every structural
identity is an explicit obligation. -/
structure PoissonVertexAlgebra (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] where
  /-- The translation derivation of the underlying commutative algebra. -/
  translation : Derivation R A A
  /-- The nonnegative products, bilinear in both entries. -/
  mode : ℕ → A →ₗ[R] A →ₗ[R] A
  /-- Only finitely many nonnegative products contribute for any pair of elements. -/
  locality : ∀ x y, ∃ B : ℕ, ∀ n, B ≤ n → mode n x y = 0
  /-- The zeroth product of a translated first entry vanishes. -/
  translation_left_zero : ∀ x y, mode 0 (translation x) y = 0
  /-- The positive products obey left sesquilinearity. -/
  translation_left_succ : ∀ n x y,
    mode (n + 1) (translation x) y = (-((n + 1 : ℕ) : R)) • mode n x y
  /-- Translation is a derivation of each product, equivalently right sesquilinearity
  together with the left translation laws. -/
  translation_mode : ∀ n x y,
    translation (mode n x y) = mode n (translation x) y + mode n x (translation y)
  /-- Each mode is a derivation in its second argument. -/
  leibniz : ∀ n x y z, mode n x (y * z) = mode n x y * z + y * mode n x z
  /-- Skew-symmetry, with the formal substitution of negative translation and lambda. -/
  skew : ∀ n x y, mode n x y = ∑ᶠ j : ℕ,
    algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (-1 : R) ^ (n + j + 1) •
      ((translation.toLinearMap ^ j) (mode (n + j) y x))
  /-- Jacobi in finite nonnegative-mode form. -/
  jacobi : ∀ m n x y z,
    mode m x (mode n y z) - mode n y (mode m x z) =
      ∑ j : Fin (m + 1), (m.choose j.val : R) • mode (m + n - j.val) (mode j.val x y) z

namespace PoissonVertexAlgebra

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

/-- Locality makes the skew-symmetry expression a genuine finite sum. -/
theorem skew_finiteSupport (P : PoissonVertexAlgebra R A) (n : ℕ) (x y : A) :
    (Function.support fun j : ℕ => algebraMap ℚ R ((j.factorial : ℚ)⁻¹) •
      (-1 : R) ^ (n + j + 1) •
        ((P.translation.toLinearMap ^ j) (P.mode (n + j) x y))).Finite := by
  obtain ⟨B, hB⟩ := P.locality x y
  apply (Set.finite_Iio B).subset
  intro j hj
  change j < B
  by_contra h
  have hm := hB (n + j) (by omega)
  simp only [Function.mem_support] at hj
  apply hj
  rw [hm, map_zero, smul_zero, smul_zero]

/-- Every differential commutative algebra has the PVA with all products zero. -/
@[expose] def zero (T : Derivation R A A) : PoissonVertexAlgebra R A where
  translation := T
  mode := 0
  locality _ _ := ⟨0, fun _ _ => rfl⟩
  translation_left_zero _ _ := rfl
  translation_left_succ _ _ _ := by simp
  translation_mode _ _ _ := by simp
  leibniz _ _ _ _ := by simp
  skew _ _ _ := by simp
  jacobi _ _ _ _ _ := by simp

@[simp] theorem zero_translation (T : Derivation R A A) : (zero T).translation = T := rfl

@[simp] theorem zero_mode (T : Derivation R A A) (n : ℕ) (x y : A) :
    (zero T).mode n x y = 0 := rfl

end PoissonVertexAlgebra

end TauCeti
