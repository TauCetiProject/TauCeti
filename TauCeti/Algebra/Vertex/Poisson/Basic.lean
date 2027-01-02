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

/-!
# Poisson vertex algebras in nonnegative-mode form

Over a commutative ℚ-algebra the locally finite modes `a_(n)b` encode the polynomial
lambda bracket by the coefficient convention `a_(n)b / n!`. The structure records
locality, both translation laws, skew-symmetry, Jacobi, and the Leibniz rule.

`TauCeti.PoissonBracket` records an ordinary Poisson bracket; the present structure
retains translation and every nonnegative mode. Poisson vertex algebras arise as the
associated graded of the Li filtration of a vertex algebra and on arc algebras; this file
supplies the shared structure for such constructions. It does not construct the Li
filtration, its associated graded, or the arc PVA.

The main declarations are the structure `TauCeti.PoissonVertexAlgebra`, its extensionality
principle, the vanishing of modes at scalars, the transfer `map_skew` of skew-symmetry along
a translation-intertwining linear map, and the zero-mode PVA
`Derivation.zeroPoissonVertexAlgebra` of a differential algebra.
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
  mode_zero_translation_left : ∀ x y, mode 0 (translation x) y = 0
  /-- The positive products of a translated first entry obey left sesquilinearity. -/
  mode_succ_translation_left : ∀ n x y,
    mode (n + 1) (translation x) y = (-((n + 1 : ℕ) : R)) • mode n x y
  /-- Translation is a derivation of each product; given the left translation laws above, this
  is equivalent to right sesquilinearity. -/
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

/-- Two PVA structures on the same algebra agree if their translations and all their modes
agree. -/
@[ext] theorem ext {P Q : PoissonVertexAlgebra R A}
    (htranslation : ∀ x, P.translation x = Q.translation x)
    (hmode : ∀ n x y, P.mode n x y = Q.mode n x y) : P = Q := by
  obtain ⟨TP, mP, _, _, _, _, _, _, _⟩ := P
  obtain ⟨TQ, mQ, _, _, _, _, _, _, _⟩ := Q
  obtain rfl : TP = TQ := Derivation.ext htranslation
  obtain rfl : mP = mQ := funext fun n ↦ LinearMap.ext₂ (hmode n)
  rfl

/-- Locality makes the skew-symmetry expression a genuine finite sum. -/
theorem skew_finiteSupport (P : PoissonVertexAlgebra R A) (n : ℕ) (x y : A) :
    (Function.support fun j : ℕ => algebraMap ℚ R ((j.factorial : ℚ)⁻¹) •
      (-1 : R) ^ (n + j + 1) •
        ((P.translation.toLinearMap ^ j) (P.mode (n + j) x y))).Finite := by
  obtain ⟨B, hB⟩ := P.locality x y
  apply (Set.finite_Iio B).subset
  intro j hj
  rw [Set.mem_Iio]
  by_contra h
  have hm := hB (n + j) (by omega)
  simp only [Function.mem_support] at hj
  apply hj
  rw [hm, map_zero, smul_zero, smul_zero]

/-- **Skew-symmetry along an intertwining map.** If a linear map `F` intertwines the translation
of `P` with a derivation `T` of the target, then `F` carries the skew-symmetry expansion of
`P` to the same expansion with `T` in place of the translation. The target need not carry
a PVA structure. -/
theorem map_skew (P : PoissonVertexAlgebra R A) {B : Type*} [CommRing B] [Algebra R B]
    (F : A →ₗ[R] B) (T : Derivation R B B) (hF : ∀ x, F (P.translation x) = T (F x))
    (n : ℕ) (x y : A) :
    F (P.mode n x y) = ∑ᶠ j : ℕ, algebraMap ℚ R ((j.factorial : ℚ)⁻¹) •
      (-1 : R) ^ (n + j + 1) • ((T.toLinearMap ^ j) (F (P.mode (n + j) y x))) := by
  rw [P.skew, map_finsum F (P.skew_finiteSupport n y x)]
  refine finsum_congr fun j ↦ ?_
  have hpow : F ((P.translation.toLinearMap ^ j) (P.mode (n + j) y x)) =
      (T.toLinearMap ^ j) (F (P.mode (n + j) y x)) := by
    simpa only [pow_apply_eq_iterate, Derivation.coeFn_coe] using
      Function.Semiconj.iterate_right hF j (P.mode (n + j) y x)
  rw [map_smul, map_smul, hpow]

variable (P : PoissonVertexAlgebra R A)

/-- Every mode vanishes on the unit in the second slot, by the Leibniz rule. -/
@[simp] theorem mode_one_right (n : ℕ) (x : A) : P.mode n x 1 = 0 := by
  simpa only [one_mul, mul_one, left_eq_add] using P.leibniz n x 1 1

/-- Every mode vanishes on a scalar in the second slot. -/
@[simp] theorem mode_algebraMap_right (n : ℕ) (x : A) (c : R) :
    P.mode n x (algebraMap R A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, mode_one_right, smul_zero]

/-- Products with a scalar in the first slot vanish by skew-symmetry. -/
@[simp] theorem mode_algebraMap_left (n : ℕ) (x : A) (c : R) :
    P.mode n (algebraMap R A c) x = 0 := by
  rw [P.skew]
  simp only [mode_algebraMap_right, map_zero, smul_zero, finsum_zero]

/-- Every mode vanishes on the unit in the first slot. -/
@[simp] theorem mode_one_left (n : ℕ) (x : A) : P.mode n 1 x = 0 := by
  simpa only [map_one] using P.mode_algebraMap_left n x 1

end PoissonVertexAlgebra

end TauCeti

namespace Derivation

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

/-- Every differential commutative algebra has the PVA with all products zero. -/
def zeroPoissonVertexAlgebra (T : Derivation R A A) : TauCeti.PoissonVertexAlgebra R A where
  translation := T
  mode := 0
  locality _ _ := ⟨0, fun _ _ => rfl⟩
  mode_zero_translation_left _ _ := rfl
  mode_succ_translation_left _ _ _ := by simp
  translation_mode _ _ _ := by simp
  leibniz _ _ _ _ := by simp
  skew _ _ _ := by simp
  jacobi _ _ _ _ _ := by simp

/-- The translation of the zero-mode PVA is the given derivation. -/
@[simp] theorem zeroPoissonVertexAlgebra_translation (T : Derivation R A A) :
    T.zeroPoissonVertexAlgebra.translation = T := (rfl)

/-- Every product of the zero-mode PVA vanishes. -/
@[simp] theorem zeroPoissonVertexAlgebra_mode (T : Derivation R A A) (n : ℕ) (x y : A) :
    T.zeroPoissonVertexAlgebra.mode n x y = 0 := (rfl)

end Derivation
