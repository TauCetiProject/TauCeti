/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Piecewise
public import TauCeti.InformationTheory.Hamming
import TauCeti.Algebra.BigOperators.Fin

/-!
# The discrete cube

The vertices of the discrete cube of dimension `k` are the tuples `ω : Fin k → Bool`, the value
`true` standing for the digit `1`; most of this file allows an arbitrary finite index type `ι` in
place of `Fin k`. The weight `|ω|` of a vertex, its number of coordinates equal to `true`, is
Mathlib's `hammingNorm ω` (`Bool` is a Boolean ring with `0 = false`), and the vertex
`fun _ ↦ false` is `0`. This file defines the data attached to a vertex through which Gowers norms
and box norms are written:

* `TauCeti.DiscreteCube.conjPow ω`, the ring endomorphism `C^{|ω|}` of `ℂ`, which is complex
  conjugation when `|ω|` is odd and the identity when `|ω|` is even;
* `TauCeti.DiscreteCube.shift ω h = ∑_{i, ω i} h i`, written `ω · h`, an additive monoid
  homomorphism in `h : ι → G`;
* `TauCeti.DiscreteCube.select ω x⁰ x¹`, the point of a product `∀ i, X i` whose `i`-th
  coordinate is `x¹ i` when `ω i` and `x⁰ i` otherwise.

With these, for `k ≥ 1`, the `2 ^ k`-th power of the Gowers `U^k` norm of a function `f : G → ℂ` on
a finite abelian group is the average over `x : G` and `h : Fin k → G` of
`∏ ω, conjPow ω (f (x + shift ω h))`, and the `2 ^ k`-th power of the box norm of
`F : (∀ i, X i) → ℂ`, for finite nonempty `X i` with their uniform probability measures, is the
average over `x⁰, x¹` of `∏ ω, conjPow ω (F (select ω x⁰ x¹))`. For `k = 0` these averages are the
average of `f` and the single value of `F`, which need not be real; the norms are then defined to be
their real parts.

Inductive arguments split the cube `Fin (k + 1) → Bool` along its first coordinate: a product over
the cube is the product of the two halves `Fin.cons false ω` and `Fin.cons true ω`
(`TauCeti.DiscreteCube.prod_cons`), and `conjPow`, `shift` and `select` are computed on
`Fin.cons b ω` from their values on `ω` (`TauCeti.DiscreteCube.conjPow_cons`,
`TauCeti.DiscreteCube.shift_cons`, `TauCeti.DiscreteCube.select_cons`), as the weight is by
`TauCeti.hammingNorm_cons`. For a cube split into two blocks of coordinates, `conjPow` and `select`
are computed on `Fin.append ω ω'` by `TauCeti.DiscreteCube.conjPow_append` and
`TauCeti.DiscreteCube.select_append`.

A configuration of points of an abelian group indexed by the vertices is a cube `ω ↦ x + ω · h`
exactly when each of its two-dimensional faces is a parallelogram
(`TauCeti.DiscreteCube.exists_eq_add_shift_iff`). This is what makes cubes invariant under Freiman
isomorphisms of order `2`.

In positive dimension, exactly half the vertices have even weight and hence leave their factor
unconjugated in the cube product (`TauCeti.natCard_even_hammingNorm`).

## References

* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11 (2001) 465–588.
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
-/

public section

open Finset ComplexConjugate

namespace TauCeti.DiscreteCube

/-! ### Splitting the cube along its first coordinate -/

/-- A product over the vertices of the cube `Fin (k + 1) → Bool` is the product over the half
whose first coordinate is `false` times the product over the half whose first coordinate is
`true`. -/
@[to_additive /-- A sum over the vertices of the cube `Fin (k + 1) → Bool` is the sum over the
half whose first coordinate is `false` plus the sum over the half whose first coordinate is
`true`. -/]
theorem prod_cons {M : Type*} [CommMonoid M] {k : ℕ} (F : (Fin (k + 1) → Bool) → M) :
    ∏ ω, F ω =
      (∏ ω : Fin k → Bool, F (Fin.cons false ω)) * ∏ ω : Fin k → Bool, F (Fin.cons true ω) := by
  rw [Fintype.prod_piFinSucc, Fintype.prod_bool, mul_comm]

/-! ### Conjugating according to the parity of the weight -/

section ConjPow

variable {ι : Type*} [Fintype ι]

/-- The ring endomorphism `C^{|ω|}` of `ℂ`: complex conjugation when the weight `hammingNorm ω`
of the vertex `ω` is odd, and the identity when it is even. -/
noncomputable def conjPow (ω : ι → Bool) : ℂ →+* ℂ :=
  if Even (hammingNorm ω) then RingHom.id ℂ else starRingEnd ℂ

/-- At even weight, `conjPow ω` is the identity endomorphism. -/
theorem conjPow_of_even {ω : ι → Bool} (h : Even (hammingNorm ω)) : conjPow ω = RingHom.id ℂ :=
  ite_eq_left h

/-- At odd weight, `conjPow ω` is the complex conjugation endomorphism. -/
theorem conjPow_of_odd {ω : ι → Bool} (h : Odd (hammingNorm ω)) : conjPow ω = starRingEnd ℂ :=
  ite_eq_right (Nat.not_even_iff_odd.mpr h)

/-- At the all-false vertex, `conjPow` is the identity endomorphism. -/
@[simp]
theorem conjPow_const_false : conjPow (fun _ : ι ↦ false) = RingHom.id ℂ :=
  conjPow_of_even (by simp [hammingNorm_eq_card_filter])

/-- Evaluating `conjPow ω` leaves its argument unchanged at even weight and conjugates it at odd
weight. This is a rewrite lemma rather than a simp rule, so that `simp` can use the norm and
conjugation rules without expanding an unknown parity into an `if`. -/
theorem conjPow_apply (ω : ι → Bool) (z : ℂ) :
    conjPow ω z = if Even (hammingNorm ω) then z else conj z := by
  unfold conjPow
  split_ifs <;> rfl

/-- At even weight, applying `conjPow ω` leaves its argument unchanged. -/
@[simp]
theorem conjPow_apply_of_even {ω : ι → Bool} (h : Even (hammingNorm ω)) (z : ℂ) :
    conjPow ω z = z := by
  simp [conjPow_apply, h]

/-- At odd weight, applying `conjPow ω` conjugates its argument. -/
@[simp]
theorem conjPow_apply_of_odd {ω : ι → Bool} (h : Odd (hammingNorm ω)) (z : ℂ) :
    conjPow ω z = conj z := by
  simp [conjPow_apply, Nat.not_even_iff_odd.2 h]

theorem conjPow_zero (z : ℂ) : conjPow (0 : ι → Bool) z = z :=
  conjPow_apply_of_even (by simp) z

@[simp]
theorem conjPow_conjPow (ω : ι → Bool) (z : ℂ) : conjPow ω (conjPow ω z) = z := by
  simp only [conjPow_apply]
  split_ifs <;> simp

/-- The endomorphism `conjPow ω` commutes with complex conjugation. -/
@[simp]
theorem conjPow_conj (ω : ι → Bool) (z : ℂ) : conjPow ω (conj z) = conj (conjPow ω z) := by
  simp only [conjPow_apply]
  split_ifs <;> rfl

/-- The endomorphism `conjPow ω` preserves the complex norm. -/
@[simp]
theorem norm_conjPow (ω : ι → Bool) (z : ℂ) : ‖conjPow ω z‖ = ‖z‖ := by
  simp only [conjPow_apply]
  split_ifs <;> simp

/-- The endomorphism `conjPow ω` of `ℂ` is continuous. -/
@[fun_prop]
theorem continuous_conjPow (ω : ι → Bool) : Continuous (conjPow ω) := by
  simp_rw [funext (conjPow_apply ω)]
  split_ifs <;> fun_prop

@[simp]
theorem conjPow_ofReal (ω : ι → Bool) (x : ℝ) : conjPow ω x = x := by
  simp only [conjPow_apply]
  split_ifs <;> simp

/-- Relabelling the coordinates of a vertex preserves its conjugation endomorphism. -/
@[simp]
theorem conjPow_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (ω : ι → Bool) :
    conjPow (ω ∘ e) = conjPow ω := by
  simp only [conjPow, Equiv.hammingNorm_comp]

/-- On `Fin.cons b ω`, `conjPow` is that of `ω`, followed by a conjugation if `b = true`. -/
theorem conjPow_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) (z : ℂ) :
    conjPow (Fin.cons b ω : Fin (k + 1) → Bool) z =
      if b then conj (conjPow ω z) else conjPow ω z := by
  cases b <;> by_cases h : Even (hammingNorm ω) <;>
    simp [conjPow_apply, hammingNorm_cons, Bool.zero_eq_false, h, Nat.even_add_one]

/-- On a concatenation `Fin.append ω ω'`, `conjPow` is the composition of those of the two parts. -/
@[simp]
theorem conjPow_append {m n : ℕ} (ω : Fin m → Bool) (ω' : Fin n → Bool) (z : ℂ) :
    conjPow (Fin.append ω ω') z = conjPow ω (conjPow ω' z) := by
  simp only [conjPow_apply, hammingNorm_append, Nat.even_add]
  split_ifs <;> simp_all

/-- In positive dimension, the product of the conjugates `conjPow ω z` of a fixed `z` over all the
vertices of the cube is the real number `‖z‖ ^ 2 ^ |ι|`: half of the factors are `z` and half are
`conj z`. -/
theorem prod_conjPow [DecidableEq ι] [Nonempty ι] (z : ℂ) :
    ∏ ω : ι → Bool, conjPow ω z = (‖z‖ : ℂ) ^ 2 ^ Fintype.card ι := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : Fin (k + 1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  rw [← (e.arrowCongr (Equiv.refl Bool)).prod_comp, hk, DiscreteCube.prod_cons]
  have h (ω : Fin (k + 1) → Bool) : conjPow (e.arrowCongr (Equiv.refl Bool) ω) z = conjPow ω z := by
    rw [← conjPow_comp_equiv e (e.arrowCongr (Equiv.refl Bool) ω)]
    congr 2
    ext i
    simp
  simp only [h, conjPow_cons, Bool.false_eq_true, ↓reduceIte, ← map_prod, Complex.mul_conj']
  simp [norm_prod, pow_succ, pow_mul]

end ConjPow

/-! ### The shift `ω · h` -/

section Shift

variable {ι : Type*} [Fintype ι] {G : Type*} [AddCommMonoid G]

/-- `ω · h`: the sum of the `h i` over the coordinates `i` where `ω i = true`, as an additive
monoid homomorphism in `h`. -/
def shift (ω : ι → Bool) : (ι → G) →+ G where
  toFun h := ∑ i, if ω i then h i else 0
  map_zero' := by simp
  map_add' h h' := by
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp

theorem shift_apply (ω : ι → Bool) (h : ι → G) : shift ω h = ∑ i, if ω i then h i else 0 :=
  (rfl)

@[simp]
theorem shift_zero (h : ι → G) : shift (0 : ι → Bool) h = 0 := by
  simp [shift_apply, Bool.zero_eq_false]

@[simp]
theorem shift_true (h : ι → G) : shift (fun _ ↦ true) h = ∑ i, h i := by
  simp [shift_apply]

/-- Additive monoid homomorphisms commute with `shift ω`. -/
theorem map_shift {H F : Type*} [AddCommMonoid H] [FunLike F G H] [AddMonoidHomClass F G H]
    (φ : F) (ω : ι → Bool) (h : ι → G) : φ (shift ω h) = shift ω (φ ∘ h) := by
  simp [shift_apply, map_sum, apply_ite φ]

/-- On `Fin.cons b ω` and `Fin.cons h₀ h`, the shift is that of `ω` and `h`, plus `h₀` if
`b = true`. -/
theorem shift_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) (h₀ : G) (h : Fin k → G) :
    shift (Fin.cons b ω : Fin (k + 1) → Bool) (Fin.cons h₀ h : Fin (k + 1) → G) =
      (if b then h₀ else 0) + shift ω h := by
  simp [shift_apply, Fin.sum_univ_succ]

/-- Switching on a coordinate `i` of a vertex adds `h i` to the shift. -/
theorem shift_update_true [DecidableEq ι] {ω : ι → Bool} {i : ι} (hi : ω i = false) (h : ι → G) :
    shift (Function.update ω i true) h = shift ω h + h i := by
  simp only [shift_apply, ← add_sum_erase _ _ (mem_univ i), Function.update_self, hi,
    Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The shift at the vertex whose only `true` coordinate is `i` is `h i`. -/
@[simp]
theorem shift_single [DecidableEq ι] (i : ι) (h : ι → G) :
    shift (Pi.single i true : ι → Bool) h = h i := by
  rw [Pi.single, shift_update_true rfl, shift_zero, zero_add]

end Shift

/-! ### Cubes and parallelograms -/

section Parallelogram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [AddCommGroup G]

/-- If every two-dimensional face of a configuration `p` of points indexed by the vertices of the
discrete cube is a parallelogram, then `p` is a cube: it is spanned by the point `p 0` and the
differences between `p 0` and its neighbours. -/
theorem eq_add_shift_of_parallelogram {p : (ι → Bool) → G}
    (hp : ∀ (ω : ι → Bool) (i j : ι), i ≠ j → ω i = false → ω j = false →
      p ω + p (Function.update (Function.update ω i true) j true) =
        p (Function.update ω i true) + p (Function.update ω j true))
    (ω : ι → Bool) :
    p ω = p 0 + shift ω fun i ↦ p (Pi.single i true) - p 0 := by
  -- `e s` is the vertex whose `true` coordinates are the elements of `s`.
  let e (s : Finset ι) : ι → Bool := fun i ↦ decide (i ∈ s)
  have he (i : ι) (s : Finset ι) : e (insert i s) = Function.update (e s) i true := by
    ext j
    by_cases h : j = i <;> simp [e, h]
  have he₀ : e ∅ = 0 := by
    ext i
    simp [e, Bool.zero_eq_false]
  -- Parallel edges of the cube have equal differences.
  have hedge (s : Finset ι) (i : ι) (hi : i ∉ s) :
      p (e (insert i s)) - p (e s) = p (Pi.single i true) - p 0 := by
    induction s using Finset.induction_on with
    | empty => rw [he, he₀, Pi.single]
    | insert j s hj ih =>
      obtain ⟨hij, hi⟩ := not_or.1 (mt mem_insert.2 hi)
      rw [← ih hi, insert_comm, he j, he i, he j]
      have := hp (e s) i j hij (by simp [e, hi]) (by simp [e, hj])
      rw [sub_eq_sub_iff_add_eq_add, add_comm, this]
  have hω : ω = e {i | ω i = true} := by
    ext i
    simp [e]
  rw [hω]
  induction ({i | ω i = true} : Finset ι) using Finset.induction_on with
  | empty => simp [he₀]
  | insert i s hi ih =>
    rw [he, shift_update_true (by simp [e, hi]), ← add_assoc, ← ih, ← hedge s i hi, he]
    abel

/-- A configuration of points indexed by the vertices of the discrete cube is a cube
`ω ↦ x + ω · h` if and only if each of its two-dimensional faces is a parallelogram. -/
theorem exists_eq_add_shift_iff {p : (ι → Bool) → G} :
    (∃ (x : G) (h : ι → G), ∀ ω, p ω = x + shift ω h) ↔
      ∀ (ω : ι → Bool) (i j : ι), i ≠ j → ω i = false → ω j = false →
        p ω + p (Function.update (Function.update ω i true) j true) =
          p (Function.update ω i true) + p (Function.update ω j true) := by
  refine ⟨?_, fun hp ↦ ⟨_, _, eq_add_shift_of_parallelogram hp⟩⟩
  rintro ⟨x, h, hp⟩ ω i j hij hi hj
  rw [hp, hp, hp, hp, shift_update_true (by rwa [Function.update_of_ne hij.symm]),
    shift_update_true hi, shift_update_true hj]
  abel

end Parallelogram

/-! ### Selecting a vertex of a box -/

section Select

variable {ι : Type*} {X : ι → Type*}

/-- The vertex selected by `ω` of the box spanned by two points `x⁰ x¹ : ∀ i, X i`: its `i`-th
coordinate is `x¹ i` where `ω i = true` and `x⁰ i` elsewhere. It is `Set.piecewise` along the
set of coordinates where `ω` is `true`. -/
def select (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) : ∀ i, X i :=
  {i | ω i = true}.piecewise x₁ x₀

/-- The vertex `select ω x⁰ x¹` is `Set.piecewise` along the coordinates where `ω` is `true`. -/
theorem select_eq_piecewise (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) :
    select ω x₀ x₁ = {i | ω i = true}.piecewise x₁ x₀ :=
  (rfl)

theorem select_apply (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) (i : ι) :
    select ω x₀ x₁ i = if ω i then x₁ i else x₀ i := by
  simp [select, Set.piecewise]

/-- Restricting or relabelling coordinates commutes with selecting a box vertex. -/
@[simp]
theorem select_comp {κ : Type*} (e : κ → ι) (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) :
    select (ω ∘ e) (fun i ↦ x₀ (e i)) (fun i ↦ x₁ (e i)) =
      fun i ↦ select ω x₀ x₁ (e i) := by
  ext i
  simp only [select_apply, Function.comp_apply]

@[simp]
theorem select_zero (x₀ x₁ : ∀ i, X i) : select (0 : ι → Bool) x₀ x₁ = x₀ := by
  ext i
  simp [select_apply, Bool.zero_eq_false]

@[simp]
theorem select_true (x₀ x₁ : ∀ i, X i) : select (fun _ ↦ true) x₀ x₁ = x₁ := by
  ext i
  simp [select_apply]

@[simp]
theorem select_self (ω : ι → Bool) (x : ∀ i, X i) : select ω x x = x := by
  ext i
  simp [select_apply]

/-- Selecting by the complementary vertex exchanges the two points spanning the box. -/
theorem select_not (ω : ι → Bool) (x₀ x₁ : ∀ i, X i) :
    select (fun i ↦ !ω i) x₀ x₁ = select ω x₁ x₀ := by
  ext i
  cases h : ω i <;> simp [select_apply, h]

/-- Selecting by the concatenation `Fin.append ω ω'` in a box spanned by two concatenated tuples
selects by `ω` in the first block of coordinates and by `ω'` in the second. -/
@[simp]
theorem select_append {A : Type*} {m n : ℕ} (ω : Fin m → Bool) (ω' : Fin n → Bool)
    (x₀ x₁ : Fin m → A) (y₀ y₁ : Fin n → A) :
    select (Fin.append ω ω') (Fin.append x₀ y₀) (Fin.append x₁ y₁) =
      Fin.append (select ω x₀ x₁) (select ω' y₀ y₁) := by
  ext i
  induction i using Fin.addCases <;> simp [select_apply]

/-- Selecting by `Fin.cons b ω` in a box spanned by `Fin.cons a₀ x₀` and `Fin.cons a₁ x₁` selects
`a₁` or `a₀` in the first coordinate according to `b`, and selects by `ω` in the others. -/
theorem select_cons {k : ℕ} {X : Fin (k + 1) → Type*} (b : Bool) (ω : Fin k → Bool) (a₀ a₁ : X 0)
    (x₀ x₁ : ∀ i : Fin k, X i.succ) :
    select (Fin.cons b ω : Fin (k + 1) → Bool) (Fin.cons a₀ x₀) (Fin.cons a₁ x₁) =
      Fin.cons (if b then a₁ else a₀) (select ω x₀ x₁) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [select_apply]

/-- In a commutative group, the sum of the coordinates of the box vertex `select ω y⁰ y¹` is the
sum of the coordinates of `y⁰` plus the shift `ω · (y¹ - y⁰)`: the vertex is the point `ω` of the
cube with base point `∑ i, y⁰ i` and steps `y¹ i - y⁰ i`. -/
theorem sum_select_eq_sum_add_shift_sub [Fintype ι] {G : Type*} [AddCommGroup G] (ω : ι → Bool)
    (y₀ y₁ : ι → G) : ∑ i, select ω y₀ y₁ i = ∑ i, y₀ i + shift ω (y₁ - y₀) := by
  rw [shift_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : ω i <;> simp [select_apply, h]

end Select

end TauCeti.DiscreteCube
