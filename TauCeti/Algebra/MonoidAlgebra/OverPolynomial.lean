/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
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
* The pairs of elements with value `0` at `X = 0` and with the same value at `X = 1` are the sums of
  the pairs `(z Xᵃ g, z Xᵇ g)` with `a, b ≥ 1`. So, for `t ∈ S` and such a pair `q`, the products of
  the pairs `(1 - t z Xᵃ g, 1 - t z Xᵇ g)` approximate `1 + t q` to any order in `t`.
* The line `1 + ε (f - 1)` joins `1` to `f ∈ S[X][G]` in the same way, with a new variable `ε` of
  the coefficient ring as its parameter, so that it can be evaluated at `X` and at `ε` separately.
* The *degree twist* `S[X][G] → S[X][G × ℤ]` is the substitution `X ↦ X V`, where `V` is the
  generator of `ℤ`: it records the degree in `X` as an exponent of `V`.

## Main definitions

* `MonoidAlgebra.degreeTwist`: the substitution `X ↦ X V`, sending `z Xᵃ g` to `z Xᵃ (g, Vᵃ)`.
* `MonoidAlgebra.pairsEqAtOne`: the pairs of elements with value `0` at `X = 0` and with the same
  value at `X = 1`.
* `MonoidAlgebra.monomialPairs`: the pairs `(z Xᵃ g, z Xᵇ g)` with `a, b ≥ 1`.
* `MonoidAlgebra.coeffLine`: the line `1 + ε (f - 1)`.

## Main results

* `MonoidAlgebra.exists_eq_X_smul_add`: an element is its value at `X = 0` plus a multiple of `X`.
* `MonoidAlgebra.exists_mem_eq_add_X_pow_smul`: density of the products of elementary factors.
* `MonoidAlgebra.mapRingHom_evalRingHom_one_add_X_smul`: the values of the line `1 + X (x - 1)`.
* `MonoidAlgebra.pairsEqAtOne_subset_closure_monomialPairs`: the pairs `(z Xᵃ g, z Xᵇ g)` generate
  `pairsEqAtOne` additively.
* `MonoidAlgebra.exists_mem_one_add_C_smul_eq_add_C_pow_smul`: density of the products of pairs of
  elementary factors.
* `MonoidAlgebra.mapRingHom_evalRingHom_C_coeffLine`,
  `MonoidAlgebra.mapRingHom_mapRingHom_evalRingHom_coeffLine`: the values of the line
  `1 + ε (f - 1)` at `X = s` and at `ε = s`.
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

/-! ### Pairs of elements which agree at `X = 1` -/

/-- The pairs of elements of `S[X][G]` with value `0` at `X = 0` and with the same value at
`X = 1`. -/
def pairsEqAtOne (S G : Type*) [CommSemiring S] [Monoid G] :
    NonUnitalSubalgebra S[X] (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) where
  carrier := {q | mapRingHom G (evalRingHom 0) q.1 = 0 ∧ mapRingHom G (evalRingHom 0) q.2 = 0 ∧
    mapRingHom G (evalRingHom 1) q.1 = mapRingHom G (evalRingHom 1) q.2}
  zero_mem' := by simp
  add_mem' := by
    rintro q q' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, map_add, h₁, h₂, h₃, h₁', h₂', h₃', add_zero]
  mul_mem' := by
    rintro q q' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_mul, Prod.snd_mul, _root_.map_mul, h₁, h₂, h₃, h₁', h₂', h₃', mul_zero]
  smul_mem' := by
    rintro a q ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, mapRingHom_smul, h₁, h₂, h₃, smul_zero]

/-- Membership in `pairsEqAtOne`: both entries vanish at `X = 0`, and they agree at `X = 1`. -/
@[simp]
theorem mem_pairsEqAtOne {q : MonoidAlgebra S[X] G × MonoidAlgebra S[X] G} :
    q ∈ pairsEqAtOne S G ↔ mapRingHom G (evalRingHom 0) q.1 = 0 ∧
      mapRingHom G (evalRingHom 0) q.2 = 0 ∧
      mapRingHom G (evalRingHom 1) q.1 = mapRingHom G (evalRingHom 1) q.2 :=
  Iff.rfl

/-- Changing the coefficients along `φ : S →+* S'` preserves `pairsEqAtOne`. -/
theorem mapRingHom_mem_pairsEqAtOne {S' : Type*} [CommSemiring S'] (φ : S →+* S')
    {q : MonoidAlgebra S[X] G × MonoidAlgebra S[X] G} (hq : q ∈ pairsEqAtOne S G) :
    (mapRingHom G (Polynomial.mapRingHom φ) q.1, mapRingHom G (Polynomial.mapRingHom φ) q.2) ∈
      pairsEqAtOne S' G := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  have h₀ (x : MonoidAlgebra S[X] G) := x.mapRingHom_evalRingHom_mapRingHom_mapRingHom φ 0
  have h (x : MonoidAlgebra S[X] G) := x.mapRingHom_evalRingHom_mapRingHom_mapRingHom φ 1
  simp only [_root_.map_zero, _root_.map_one] at h₀ h
  exact ⟨by simp [h₀, h₁], by simp [h₀, h₂], by simp [h, h₃]⟩

/-- The pairs `(z Xᵃ g, z Xᵇ g)` with `a, b ≥ 1`. -/
def monomialPairs (S G : Type*) [CommSemiring S] :
    Set (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) :=
  {q | ∃ (g : G) (z : S) (a b : ℕ),
    q = (single g (monomial (a + 1) z), single g (monomial (b + 1) z))}

omit [Monoid G] in
/-- Membership in `monomialPairs`. -/
theorem mem_monomialPairs {q : MonoidAlgebra S[X] G × MonoidAlgebra S[X] G} :
    q ∈ monomialPairs S G ↔ ∃ (g : G) (z : S) (a b : ℕ),
      q = (single g (monomial (a + 1) z), single g (monomial (b + 1) z)) :=
  Iff.rfl

/-- The entries `z Xᵃ g` and `z Xᵇ g`, for `a, b ≥ 1`, vanish at `X = 0` and agree at `X = 1`. -/
theorem monomialPairs_subset_pairsEqAtOne : monomialPairs S G ⊆ pairsEqAtOne S G := by
  rintro _ ⟨g, z, a, b, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [eval_monomial]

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

/-! ### Pairs of elementary factors -/

/-- Every pair of elements of `S[X][G]` with value `0` at `X = 0` and with the same value at `X = 1`
is a sum of pairs `(z Xᵃ g, z Xᵇ g)` with `a, b ≥ 1`. -/
theorem pairsEqAtOne_subset_closure_monomialPairs :
    (pairsEqAtOne S G : Set (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G)) ⊆
      AddSubmonoid.closure (monomialPairs S G) := by
  -- It holds for the pair of `X y` and `X y(1)`, in either order.
  have key (y : MonoidAlgebra S[X] G) :
      ((X : S[X]) • y, (X : S[X]) • mapRingHom G C
          (mapRingHom G (evalRingHom 1) y)) ∈
        AddSubmonoid.closure (monomialPairs S G) ∧
      ((X : S[X]) • mapRingHom G C (mapRingHom G (evalRingHom 1) y),
          (X : S[X]) • y) ∈ AddSubmonoid.closure (monomialPairs S G) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero =>
      simp only [_root_.map_zero, smul_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    | add y y' hy hy' =>
      simpa only [map_add, smul_add, Prod.mk_add_mk] using
        And.intro (add_mem hy.1 hy'.1) (add_mem hy.2 hy'.2)
    | single g p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simpa only [single_add, map_add, smul_add, Prod.mk_add_mk] using
          And.intro (add_mem hp.1 hq.1) (add_mem hp.2 hq.2)
      | monomial a z =>
        exact ⟨AddSubmonoid.subset_closure ⟨g, z, a, 0, by
            simp [X_mul_monomial, X_mul_C, C_mul_X_eq_monomial]⟩,
          AddSubmonoid.subset_closure ⟨g, z, 0, a, by
            simp [X_mul_monomial, X_mul_C, C_mul_X_eq_monomial]⟩⟩
  rintro ⟨y₁, y₂⟩ ⟨h₁, h₂, h⟩
  obtain ⟨x₁, hx₁⟩ := exists_eq_X_smul_add y₁
  obtain ⟨x₂, hx₂⟩ := exists_eq_X_smul_add y₂
  simp only [h₁, h₂, _root_.map_zero, add_zero] at hx₁ hx₂
  have h' : mapRingHom G (evalRingHom 1) x₁ =
      mapRingHom G (evalRingHom 1) x₂ := by
    simpa [hx₁, hx₂, mapRingHom_smul] using h
  -- `(X x₁, X x₂) = (X x₁, X c) + (X c, X x₂) + (X (-c), X (-c))` for the common value `c`.
  convert add_mem (add_mem (key x₁).1 (key x₂).2) (key (-mapRingHom G C
    (mapRingHom G (evalRingHom 1) x₂))).1 using 1
  simp [hx₁, hx₂, h']

/-- **Density of products of pairs of elementary factors.** Let `t ∈ S`, and let `q` be a pair of
elements of `S[X][G]` with value `0` at `X = 0` and with the same value at `X = 1`. A submonoid
containing the pairs `(1 - t z Xᵃ g, 1 - t z Xᵇ g)`, for `a, b ≥ 1`, contains an element congruent
to `1 + t q` modulo any given power of `t`. -/
theorem exists_mem_one_add_C_smul_eq_add_C_pow_smul
    {N : Submonoid (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G)} {t : S}
    (hN : ∀ (g : G) (z : S) (a b : ℕ), 0 < a → 0 < b →
      (1 - single g (C (t * z) * X ^ a), 1 - single g (C (t * z) * X ^ b)) ∈ N)
    {q : MonoidAlgebra S[X] G × MonoidAlgebra S[X] G} (hq : q ∈ pairsEqAtOne S G) (r : ℕ) :
    ∃ p ∈ N, ∃ y, 1 + (C t : S[X]) • q = p + (C (t ^ r) : S[X]) • y := by
  have hsN (e : MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) (he : e ∈ monomialPairs S G) (k : ℕ) :
      1 + (C t : S[X]) ^ (k + 1) • e ∈ N := by
    obtain ⟨g, z, a, b, rfl⟩ := he
    convert hN g (-(t ^ k * z)) (a + 1) (b + 1) a.succ_pos b.succ_pos using 1
    ext1 <;> simp [← C_pow, C_mul_monomial, C_mul_X_pow_eq_monomial, ← mul_assoc, ← pow_succ',
      -map_pow, -map_mul]
  obtain ⟨w, -, hw, y, -, hy⟩ := N.exists_one_add_smul_mem_eq_add_pow_smul
    monomialPairs_subset_pairsEqAtOne pairsEqAtOne_subset_closure_monomialPairs hsN hq r
  exact ⟨_, hw, (C t : S[X]) • y, by rw [hy, C_pow]; module⟩

/-! ### The line from `1` to an element of `S[G]` -/

/-- The value at `X = s` of the line `1 + X (x - 1)` is `1 + s (x - 1)`. -/
@[simp]
theorem mapRingHom_evalRingHom_one_add_X_smul (x : MonoidAlgebra S G) (s : S) :
    mapRingHom G (evalRingHom s) (1 + (X : S[X]) • (mapRingHom G C x - 1)) = 1 + s • (x - 1) := by
  simp [mapRingHom_smul]

/-- The line `1 + X (x - 1)` has value `1` at `X = 0`. -/
theorem mapRingHom_evalRingHom_zero_one_add_X_smul (x : MonoidAlgebra S G) :
    mapRingHom G (evalRingHom 0) (1 + (X : S[X]) • (mapRingHom G C x - 1)) = 1 := by
  simp

/-- The line `1 + X (x - 1)` is natural in the coefficient ring. -/
@[simp]
theorem mapRingHom_mapRingHom_one_add_X_smul {S' : Type*} [CommRing S'] (x : MonoidAlgebra S G)
    (φ : S →+* S') :
    mapRingHom G (Polynomial.mapRingHom φ) (1 + (X : S[X]) • (mapRingHom G C x - 1)) =
      1 + (X : S'[X]) • (mapRingHom G C (mapRingHom G φ x) - 1) := by
  have h : mapRingHom G (Polynomial.mapRingHom φ) (mapRingHom G C x) =
      mapRingHom G C (mapRingHom G φ x) := by
    simp only [← RingHom.comp_apply, ← mapRingHom_comp, mapRingHom_comp_C]
  simp [mapRingHom_smul, h]

/-! ### The line from `1` to an element of `S[X][G]` -/

/-- The line `1 + ε (f - 1)` from `1` to `f ∈ S[X][G]`, an element of `S[ε][X][G]`: its parameter
`ε` is a new variable of the coefficient ring. -/
def coeffLine (f : MonoidAlgebra S[X] G) : MonoidAlgebra S[X][X] G :=
  1 + (C X : S[X][X]) • (mapRingHom G (Polynomial.mapRingHom C) f - 1)

/-- The defining formula of the line `1 + ε (f - 1)`. -/
theorem coeffLine_def (f : MonoidAlgebra S[X] G) :
    coeffLine f = 1 + (C X : S[X][X]) • (mapRingHom G (Polynomial.mapRingHom C) f - 1) :=
  (rfl)

/-- The value at `X = s` of the line `1 + ε (f - 1)` from `1` to `f` is the line from `1` to the
value of `f` at `X = s`. -/
@[simp]
theorem mapRingHom_evalRingHom_C_coeffLine (f : MonoidAlgebra S[X] G) (s : S) :
    mapRingHom G (evalRingHom (C s)) (coeffLine f) =
      1 + (X : S[X]) • (mapRingHom G C (mapRingHom G (evalRingHom s) f) - 1) := by
  simp [coeffLine, mapRingHom_smul, mapRingHom_evalRingHom_mapRingHom_mapRingHom]

/-- If `f` has value `1` at `X = 0`, then so does the line `1 + ε (f - 1)`. -/
theorem mapRingHom_evalRingHom_zero_coeffLine {f : MonoidAlgebra S[X] G}
    (hf : mapRingHom G (evalRingHom 0) f = 1) :
    mapRingHom G (evalRingHom 0) (coeffLine f) = 1 := by
  simpa [hf] using f.mapRingHom_evalRingHom_C_coeffLine 0

/-- The value at `ε = s` of the line `1 + ε (f - 1)` is `1 + s (f - 1)`. At `s = 1` it is `f`. -/
@[simp]
theorem mapRingHom_mapRingHom_evalRingHom_coeffLine (f : MonoidAlgebra S[X] G) (s : S) :
    mapRingHom G (Polynomial.mapRingHom (evalRingHom s)) (coeffLine f) =
      1 + (C s : S[X]) • (f - 1) := by
  have h : mapRingHom G (Polynomial.mapRingHom (evalRingHom s))
      (mapRingHom G (Polynomial.mapRingHom C) f) = f := by
    ext g n
    simp
  simp [coeffLine, mapRingHom_smul, h]

/-- If `f` and `f'` have value `1` at `X = 0` and agree at `X = 1`, then `f - 1` and `f' - 1` form a
pair in `pairsEqAtOne`. -/
theorem sub_one_mem_pairsEqAtOne {f f' : MonoidAlgebra S[X] G}
    (hf : mapRingHom G (evalRingHom 0) f = 1) (hf' : mapRingHom G (evalRingHom 0) f' = 1)
    (h : mapRingHom G (evalRingHom 1) f = mapRingHom G (evalRingHom 1) f') :
    (f - 1, f' - 1) ∈ pairsEqAtOne S G := by
  simp [hf, hf', h]

/-- Let `f` and `f'` have value `1` at `X = 0` and agree at `X = 1`. Then the pair of lines
`1 + ε (f - 1)` and `1 + ε (f' - 1)` is `1 + ε q` for a pair `q` in `pairsEqAtOne`. -/
theorem exists_mem_pairsEqAtOne_coeffLine_eq {f f' : MonoidAlgebra S[X] G}
    (hf : mapRingHom G (evalRingHom 0) f = 1) (hf' : mapRingHom G (evalRingHom 0) f' = 1)
    (h : mapRingHom G (evalRingHom 1) f = mapRingHom G (evalRingHom 1) f') :
    ∃ q ∈ pairsEqAtOne S[X] G, (coeffLine f, coeffLine f') = 1 + (C X : S[X][X]) • q :=
  ⟨_, mapRingHom_mem_pairsEqAtOne C (sub_one_mem_pairsEqAtOne hf hf' h), by
    ext1 <;> simp [coeffLine]⟩

end CommRing

end MonoidAlgebra
