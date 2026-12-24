/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import TauCeti.Algebra.Algebra.SuccessiveApproximation
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Monoid algebras over a polynomial ring

For a commutative ring `S` and a monoid `G`, an element of the monoid algebra `S[X][G]` is a
polynomial family of elements of `S[G]`: its value at `s ∈ S` is its image under
`MonoidAlgebra.mapRingHom G (Polynomial.evalRingHom s)`. This file relates an element to its value
at `X = 0`, and describes the elements with value `1` there.

* The *elementary factors* `1 - z Xᵃ g`, with `a ≥ 1`, have value `1` at `X = 0`, and their
  products approximate every element with value `1` at `X = 0` to any order in `X`. So a
  multiplicative construction on these elements which preserves congruences modulo powers of `X` is
  determined by its values at the elementary factors.
* The line `1 + X (x - 1)` joins `1`, its value at `X = 0`, to `x ∈ S[G]`, its value at `X = 1`.
* The *degree twist* `S[X][G] → S[X][G × ℤ]` is the substitution `X ↦ X V`, where `V` is the
  generator of `ℤ`: it records the degree in `X` as an exponent of `V`.

## Main definitions

* `MonoidAlgebra.degreeTwist`: the substitution `X ↦ X V`, sending `z Xᵃ g` to `z Xᵃ (g, Vᵃ)`.

## Main results

* `MonoidAlgebra.exists_eq_X_smul_add`: an element is its value at `X = 0` plus a multiple of `X`.
* `MonoidAlgebra.exists_mem_eq_add_X_pow_smul`: density of the products of elementary factors.
* `MonoidAlgebra.mapRingHom_evalRingHom_one_add_X_smul`: the values of the line `1 + X (x - 1)`.
* `MonoidAlgebra.degreeTwist_single_monomial`, `MonoidAlgebra.degreeTwist_X_pow_smul`,
  `MonoidAlgebra.mapRingHom_degreeTwist`: the degree twist on monomials and on multiples of `Xʳ`,
  and its naturality in `S`.
-/

public section

noncomputable section

open Polynomial

namespace MonoidAlgebra

section CommSemiring

variable {S G : Type*} [CommSemiring S] [Monoid G]

/-- An element of `S[X][G]` with constant coefficients has the same value everywhere. -/
@[simp]
theorem mapRingHom_evalRingHom_mapRingHom_C (x : MonoidAlgebra S G) (s : S) :
    mapRingHom G (evalRingHom s) (mapRingHom G C x) = x := by
  ext g
  simp

/-- The value at a point is natural in the coefficient ring: changing the coefficients along
`φ : S →+* S'` and then setting `X = φ s` is the same as setting `X = s` and then applying `φ`. -/
theorem mapRingHom_evalRingHom_mapRingHom_mapRingHom {S' : Type*} [CommSemiring S']
    (x : MonoidAlgebra S[X] G) (φ : S →+* S') (s : S) :
    mapRingHom G (evalRingHom (φ s)) (mapRingHom G (Polynomial.mapRingHom φ) x) =
      mapRingHom G φ (mapRingHom G (evalRingHom s) x) := by
  ext g
  simp

/-- An element of `S[X][G]` is its value at `X = 0` plus a multiple of `X`. -/
theorem exists_eq_X_smul_add (x : MonoidAlgebra S[X] G) :
    ∃ y, x = (X : S[X]) • y + mapRingHom G C (mapRingHom G (evalRingHom 0) x) := by
  refine ⟨map divX_hom x, ?_⟩
  ext1
  ext1 g
  simp [← coeff_zero_eq_eval_zero, X_mul_divX_add]

/-! ### The degree twist -/

/-- The *degree twist*, the substitution `X ↦ X V` from `S[X][G]` to `S[X][G × ℤ]`, where `V` is
the generator of `ℤ`. It sends `z Xᵃ g` to `z Xᵃ (g, Vᵃ)`. -/
def degreeTwist : MonoidAlgebra S[X] G →+* MonoidAlgebra S[X] (G × Multiplicative ℤ) :=
  (curryRingEquiv.symm : _ ≃+* MonoidAlgebra S[X] (G × Multiplicative ℤ)).toRingHom.comp
    (mapRingHom G (eval₂RingHom (singleOneRingHom.comp C) (single (Multiplicative.ofAdd 1) X)))

/-- The degree twist sends `z Xᵃ g` to `z Xᵃ (g, Vᵃ)`. -/
@[simp]
theorem degreeTwist_single_monomial (g : G) (a : ℕ) (z : S) :
    degreeTwist (single g (monomial a z)) =
      single (g, Multiplicative.ofAdd (a : ℤ)) (monomial a z) := by
  simp [degreeTwist, eval₂_monomial, single_pow, single_mul_single, ← ofAdd_nsmul,
    C_mul_X_pow_eq_monomial]

/-- The degree twist sends `Xʳ x` to `Xʳ Vʳ` times the twist of `x`. -/
theorem degreeTwist_X_pow_smul (x : MonoidAlgebra S[X] G) (r : ℕ) :
    degreeTwist ((X ^ r : S[X]) • x) =
      (X ^ r : S[X]) • (single (1, Multiplicative.ofAdd (r : ℤ)) 1 * degreeTwist x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy, mul_add]
  | single g p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [single_add, map_add, smul_add, mul_add, hp, hq]
    | monomial n a => simp [X_pow_mul_monomial, single_mul_single, ← ofAdd_add, add_comm]

/-- The degree twist is natural in the coefficient ring. -/
theorem mapRingHom_degreeTwist {S' : Type*} [CommSemiring S'] (x : MonoidAlgebra S[X] G)
    (φ : S →+* S') :
    mapRingHom _ (Polynomial.mapRingHom φ) (degreeTwist x) =
      degreeTwist (mapRingHom G (Polynomial.mapRingHom φ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [single_add, map_add, hp, hq]
    | monomial n a => simp

end CommSemiring

section CommRing

variable {S G : Type*} [CommRing S] [Monoid G]

/-! ### Elementary factors -/

/-- **Density of products of elementary factors.** Let `f ∈ S[X][G]` have value `1` at `X = 0`. A
submonoid containing the elementary factors `1 - z Xᵃ g`, for `a ≥ 1`, contains an element
congruent to `f` modulo any given power of `X`. -/
theorem exists_mem_eq_add_X_pow_smul {N : Submonoid (MonoidAlgebra S[X] G)}
    (hN : ∀ (g : G) (z : S) (a : ℕ), 0 < a → 1 - single g (C z * X ^ a) ∈ N)
    {f : MonoidAlgebra S[X] G} (hf : mapRingHom G (evalRingHom 0) f = 1) (r : ℕ) :
    ∃ p ∈ N, ∃ y, f = p + (X ^ r : S[X]) • y := by
  obtain ⟨x, hx⟩ := exists_eq_X_smul_add f
  rw [hf, _root_.map_one, add_comm] at hx
  -- The monomials `z Xᵃ g` generate `S[X][G]` additively.
  let s : Set (MonoidAlgebra S[X] G) := {e | ∃ g a z, e = single g (monomial a z)}
  have hs (x : MonoidAlgebra S[X] G) : x ∈ AddSubmonoid.closure s := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single g p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [single_add]; exact add_mem hp hq
      | monomial a z => exact AddSubmonoid.subset_closure ⟨g, a, z, rfl⟩
  have hsN (e : MonoidAlgebra S[X] G) (he : e ∈ s) (k : ℕ) : 1 + (X : S[X]) ^ (k + 1) • e ∈ N := by
    obtain ⟨g, a, z, rfl⟩ := he
    convert hN g (-z) (a + (k + 1)) (by omega) using 1
    simp [C_mul_X_pow_eq_monomial]
  obtain ⟨w, -, hw, y, -, hxw⟩ := N.exists_one_add_smul_mem_eq_add_pow_smul (I := ⊤)
    (fun _ _ ↦ trivial) (fun x _ ↦ hs x) hsN (x := x) trivial r
  exact ⟨_, hw, (X : S[X]) • y, by rw [hx, hxw]; module⟩

/-! ### The line from `1` to an element of `S[G]` -/

/-- The value at `X = s` of the line `1 + X (x - 1)` is `1 + s (x - 1)`. -/
theorem mapRingHom_evalRingHom_one_add_X_smul (x : MonoidAlgebra S G) (s : S) :
    mapRingHom G (evalRingHom s) (1 + (X : S[X]) • (mapRingHom G C x - 1)) = 1 + s • (x - 1) := by
  simp [mapRingHom_smul]

/-- The line `1 + X (x - 1)` has value `1` at `X = 0`. -/
theorem mapRingHom_evalRingHom_zero_one_add_X_smul (x : MonoidAlgebra S G) :
    mapRingHom G (evalRingHom 0) (1 + (X : S[X]) • (mapRingHom G C x - 1)) = 1 := by
  simp [mapRingHom_evalRingHom_one_add_X_smul]

/-- The line `1 + X (x - 1)` is natural in the coefficient ring. -/
theorem mapRingHom_mapRingHom_one_add_X_smul {S' : Type*} [CommRing S'] (x : MonoidAlgebra S G)
    (φ : S →+* S') :
    mapRingHom G (Polynomial.mapRingHom φ) (1 + (X : S[X]) • (mapRingHom G C x - 1)) =
      1 + (X : S'[X]) • (mapRingHom G C (mapRingHom G φ x) - 1) := by
  have h : mapRingHom G (Polynomial.mapRingHom φ) (mapRingHom G C x) =
      mapRingHom G C (mapRingHom G φ x) := by
    simp only [← RingHom.comp_apply, ← mapRingHom_comp, mapRingHom_comp_C]
  simp [mapRingHom_smul, h]

end CommRing

end MonoidAlgebra
