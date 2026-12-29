/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.KnotTheory.Khovanov.Odd.SkewExteriorAlgebra.Basis
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Algebra.Module.GradedModule.Basis

/-!
# The gradings of the skew exterior algebra

The defining relations of the skew exterior algebra on `S` are homogeneous for any assignment of
degrees in a commutative monoid to the elements of `S`. So the spans of the monomials of a given
total degree form a grading of the algebra. This file constructs that grading and three
specializations used in Khovanov-type theories:

* the *length grading* by `ℕ`, with every generator in degree `1`;
* the *superdegree*, the length modulo two, for which homogeneous elements of superdegrees `a` and
  `b` commute up to `p ^ (a * b)`;
* the *quantum grading* by `ℤ`, in which a monomial of length `b` on `c` circles has degree
  `c - 2 * b`. It is a grading of the module: products are additive for the quantum degree minus
  `c`.

For `p ^ 2 = 1` the pieces are described by the coordinates in the basis of ordered monomials.

## Main definitions

* `TauCeti.Khovanov.SkewExteriorAlgebra.instGradedAlgebraWordSpan`: the grading for degrees of the
  generators in a commutative monoid.
* `TauCeti.Khovanov.SkewExteriorAlgebra.lengthGrading`,
  `TauCeti.Khovanov.SkewExteriorAlgebra.superGrading`: the gradings by length and superdegree.
* `TauCeti.Khovanov.SkewExteriorAlgebra.quantumGrading`: the quantum grading.

## Main results

* `TauCeti.Khovanov.SkewExteriorAlgebra.mem_wordSpan_iff`, with its specializations
  `TauCeti.Khovanov.SkewExteriorAlgebra.mem_lengthGrading_iff`,
  `TauCeti.Khovanov.SkewExteriorAlgebra.mem_superGrading_iff` and
  `TauCeti.Khovanov.SkewExteriorAlgebra.mem_quantumGrading_piece_iff`: the pieces in coordinates.
* `TauCeti.Khovanov.SkewExteriorAlgebra.mul_eq_pow_smul_mul_of_mem_lengthGrading` and
  `TauCeti.Khovanov.SkewExteriorAlgebra.mul_eq_pow_smul_mul_of_mem_superGrading`: homogeneous
  elements commute up to a power of `p`.
* `TauCeti.Khovanov.SkewExteriorAlgebra.finrank_lengthGrading`: for `p ^ 2 = 1` and nontrivial
  coefficients the piece of length `b` on `c` circles has rank `c.choose b`.

## References

* J. Migdail, S. Wehrli, *Functoriality of odd and generalized Khovanov homology in `ℝ³ × I`*,
  §3.3.
* P. Ozsváth, J. Rasmussen, Z. Szabó, *Odd Khovanov homology*, Algebr. Geom. Topol. 13 (2013),
  §1.3.
-/

public section

open DirectSum Finset
open TauCeti.GradedAlgebra (isInternal_wordSpan_of_algHom map_mem_of_mem_wordSpan mem_wordSpan_self
  prod_mem_wordSpan_of_eq wordSpan wordSpan_induction)

namespace TauCeti.Khovanov.SkewExteriorAlgebra

variable {R : Type*} [CommSemiring R] {p : R} {S T : Type*}

/-! ### Gradings by degrees of the generators -/

/-- The algebra map induced by a map of types which preserves the degrees of the generators
preserves the degree of every homogeneous element. -/
theorem map_mem_wordSpan {Γ : Type*} [AddMonoid Γ] {deg : S → Γ} {deg' : T → Γ} {f : S → T}
    (hf : ∀ i, deg' (f i) = deg i) {n : Γ} {x : SkewExteriorAlgebra R p S}
    (hx : x ∈ wordSpan R (gen R p) deg n) : map R p f x ∈ wordSpan R (gen R p) deg' n := by
  simpa using map_mem_of_mem_wordSpan (map R p f) (AddMonoidHom.id Γ)
    (fun i ↦ by simpa [hf] using mem_wordSpan_self (R := R) (gen R p) deg' (f i)) hx

section WordSpan

variable {Γ : Type*} [AddCommMonoid Γ]

/-- For any degrees of the generators in a commutative monoid, the spans of the monomials of given
total degree form an internal direct sum. -/
theorem isInternal_wordSpan [DecidableEq Γ] (deg : S → Γ) :
    DirectSum.IsInternal (wordSpan R (gen R p) deg) := by
  let e (i : S) := DirectSum.of (fun n ↦ ↥(wordSpan R (gen R p) deg n)) (deg i)
    ⟨gen R p i, mem_wordSpan_self (gen R p) deg i⟩
  have hsq (i : S) : e i * e i = 0 := by
    rw [DirectSum.of_mul_of, ← map_zero (DirectSum.of _ (deg i + deg i))]
    refine congrArg _ (Subtype.ext ?_)
    rw [SetLike.coe_gMul, gen_mul_self, ZeroMemClass.coe_zero]
  have hof {m n : Γ} (h : m = n) {x : wordSpan R (gen R p) deg m} {y : wordSpan R (gen R p) deg n}
      (hxy : (x : SkewExteriorAlgebra R p S) = y) :
      DirectSum.of (fun n ↦ ↥(wordSpan R (gen R p) deg n)) m x = DirectSum.of _ n y := by
    subst h
    rw [Subtype.ext hxy]
  have hcomm (i j : S) : e i * e j = p • (e j * e i) := by
    rw [DirectSum.of_mul_of, DirectSum.of_mul_of, ← DirectSum.of_smul]
    refine hof (add_comm _ _) ?_
    rw [SetLike.val_smul, SetLike.coe_gMul, SetLike.coe_gMul, gen_mul_gen]
  refine isInternal_wordSpan_of_algHom (gen R p) deg (lift e hsq fun i j _ ↦ hcomm i j) ?_ ?_
  · ext i
    simp only [AlgHom.comp_apply, lift_gen, AlgHom.id_apply]
    exact DirectSum.coeAlgHom_of (wordSpan R (gen R p) deg) (deg i) _
  · intro i
    rw [lift_gen]
    exact DirectSum.of_mem_summand _ _

/-- The grading of the skew exterior algebra induced by degrees of the generators in a commutative
monoid. -/
noncomputable instance instGradedAlgebraWordSpan [DecidableEq Γ] (deg : S → Γ) :
    GradedAlgebra (wordSpan R (gen R p) deg) :=
  (isInternal_wordSpan deg).gradedAlgebra

variable [LinearOrder S]

/-- The degree of an ordered monomial is the sum of the degrees of its generators. -/
theorem orderedProd_mem_wordSpan (deg : S → Γ) (A : Finset S) :
    orderedProd (gen R p) A ∈ wordSpan R (gen R p) deg (∑ i ∈ A, deg i) := by
  rw [orderedProd_def]
  exact prod_mem_wordSpan_of_eq (by rw [← orderedSum_def, orderedSum_eq_sum])

/-- **The graded pieces in coordinates.** For `p ^ 2 = 1` an element is homogeneous of degree `n`
exactly when only ordered monomials of degree `n` occur in it. -/
theorem mem_wordSpan_iff (hp : p ^ 2 = 1) {deg : S → Γ} {n : Γ} {x : SkewExteriorAlgebra R p S} :
    x ∈ wordSpan R (gen R p) deg n ↔
      ∀ A, (basis hp).repr x A ≠ 0 → ∑ i ∈ A, deg i = n := by
  classical
  simpa only [InternalGrading.ofDecomposition_piece] using
    (InternalGrading.ofDecomposition (wordSpan R (gen R p) deg)).mem_piece_iff_repr (basis hp)
      (fun A ↦ ∑ i ∈ A, deg i) (fun A ↦ by simpa using orderedProd_mem_wordSpan deg A)

end WordSpan

/-! ### Length and superdegree -/

variable (R p S) in
/-- The **length grading**: the piece of degree `n` is spanned by the products of `n` generators. -/
abbrev lengthGrading : ℕ → Submodule R (SkewExteriorAlgebra R p S) :=
  wordSpan R (gen R p) fun _ ↦ 1

variable (R p S) in
/-- The **superdegree grading**: the length modulo two. -/
abbrev superGrading : ZMod 2 → Submodule R (SkewExteriorAlgebra R p S) :=
  wordSpan R (gen R p) fun _ ↦ 1

/-- An element of length `n` has superdegree `n` modulo two. -/
theorem mem_superGrading_of_mem_lengthGrading {n : ℕ} {x : SkewExteriorAlgebra R p S}
    (hx : x ∈ lengthGrading R p S n) : x ∈ superGrading R p S n := by
  simpa using map_mem_of_mem_wordSpan (AlgHom.id R _) (Nat.castAddMonoidHom (ZMod 2))
    (fun i ↦ by simpa using mem_wordSpan_self (R := R) (gen R p) (fun _ ↦ (1 : ZMod 2)) i) hx

/-- If all monomials of degrees `a` and `b` commute up to the action of the same scalar `c`, then so
do all homogeneous elements of these degrees. -/
private theorem mul_eq_smul_mul_of_mem_wordSpan {Γ : Type*} [AddMonoid Γ] {deg : S → Γ}
    {a b : Γ} {c : R} (h : ∀ l m : List S, (l.map deg).sum = a → (m.map deg).sum = b →
      (l.map (gen R p)).prod * (m.map (gen R p)).prod =
        c • ((m.map (gen R p)).prod * (l.map (gen R p)).prod))
    {x y : SkewExteriorAlgebra R p S} (hx : x ∈ wordSpan R (gen R p) deg a)
    (hy : y ∈ wordSpan R (gen R p) deg b) : x * y = c • (y * x) := by
  induction hx using wordSpan_induction with
  | word l hl =>
    induction hy using wordSpan_induction with
    | word m hm => exact h l m hl hm
    | zero => simp
    | add y z _ _ hy hz => simp only [mul_add, add_mul, smul_add, hy, hz]
    | smul r y _ hy => rw [mul_smul_comm, smul_mul_assoc, hy, smul_comm]
  | zero => simp
  | add x z _ _ hx hz => simp only [mul_add, add_mul, smul_add, hx, hz]
  | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx, smul_comm]

/-- The scalar `p ^ (k * l)` for commuting monomials of lengths `k` and `l` only depends on `k * l`
modulo two. -/
private theorem prod_mul_prod_eq_pow_mod_two (l m : List S) :
    (l.map (gen R p)).prod * (m.map (gen R p)).prod =
      p ^ (l.length * m.length % 2) • ((m.map (gen R p)).prod * (l.map (gen R p)).prod) := by
  rw [prod_mul_prod]
  obtain rfl | hl := eq_or_ne l []
  · simp
  obtain rfl | hm := eq_or_ne m []
  · simp
  -- The product of the two monomials has at least two factors, so `p ^ 2` fixes it.
  have h : p ^ 2 • ((m.map (gen R p)).prod * (l.map (gen R p)).prod) =
      (m.map (gen R p)).prod * (l.map (gen R p)).prod := by
    have hlen : 2 ≤ (m ++ l).length := by
      have := List.length_pos_of_ne_nil hl
      have := List.length_pos_of_ne_nil hm
      rw [List.length_append]
      omega
    simpa using sq_smul_prod (R := R) (p := p) hlen
  have hpow (k : ℕ) := MulAction.mem_stabilizerSubmonoid_iff.1
    (pow_mem (MulAction.mem_stabilizerSubmonoid_iff.2 h) k)
  conv_lhs => rw [← Nat.mod_add_div (l.length * m.length) 2, pow_add, pow_mul, mul_smul, hpow]

/-- Homogeneous elements of lengths `m` and `n` commute up to `p ^ (m * n)`. -/
theorem mul_eq_pow_smul_mul_of_mem_lengthGrading {m n : ℕ} {x y : SkewExteriorAlgebra R p S}
    (hx : x ∈ lengthGrading R p S m) (hy : y ∈ lengthGrading R p S n) :
    x * y = p ^ (m * n) • (y * x) :=
  mul_eq_smul_mul_of_mem_wordSpan (fun l l' hl hl' ↦ by
    obtain rfl : l.length = m := by simpa using hl
    obtain rfl : l'.length = n := by simpa using hl'
    exact prod_mul_prod l l') hx hy

/-- **Skew commutativity.** Homogeneous elements of superdegrees `a` and `b` commute up to
`p ^ (a * b)`: they commute unless both are odd, and then they commute up to `p`. -/
theorem mul_eq_pow_smul_mul_of_mem_superGrading {a b : ZMod 2} {x y : SkewExteriorAlgebra R p S}
    (hx : x ∈ superGrading R p S a) (hy : y ∈ superGrading R p S b) :
    x * y = p ^ (a * b).val • (y * x) :=
  mul_eq_smul_mul_of_mem_wordSpan (fun l l' hl hl' ↦ by
    obtain rfl : (l.length : ZMod 2) = a := by simpa using hl
    obtain rfl : (l'.length : ZMod 2) = b := by simpa using hl'
    rw [← Nat.cast_mul, ZMod.val_natCast]
    exact prod_mul_prod_eq_pow_mod_two l l') hx hy

section Coordinates

variable [LinearOrder S]

/-- The ordered monomial of a finite subset `A` has length `#A`. -/
theorem orderedProd_mem_lengthGrading (A : Finset S) :
    orderedProd (gen R p) A ∈ lengthGrading R p S #A := by
  rw [card_eq_sum_ones]
  exact orderedProd_mem_wordSpan _ A

/-- For `p ^ 2 = 1` an element has length `n` exactly when only ordered monomials of `n` generators
occur in it. -/
theorem mem_lengthGrading_iff (hp : p ^ 2 = 1) {n : ℕ} {x : SkewExteriorAlgebra R p S} :
    x ∈ lengthGrading R p S n ↔ ∀ A, (basis hp).repr x A ≠ 0 → #A = n := by
  simp [mem_wordSpan_iff hp]

/-- For `p ^ 2 = 1` an element has superdegree `a` exactly when only ordered monomials of length
congruent to `a` modulo two occur in it. -/
theorem mem_superGrading_iff (hp : p ^ 2 = 1) {a : ZMod 2} {x : SkewExteriorAlgebra R p S} :
    x ∈ superGrading R p S a ↔ ∀ A, (basis hp).repr x A ≠ 0 → (#A : ZMod 2) = a := by
  simp [mem_wordSpan_iff hp]

end Coordinates

/-- For `p ^ 2 = 1` and nontrivial coefficients the piece of length `n` on `c` generators has rank
`c.choose n`. -/
theorem finrank_lengthGrading [Nontrivial R] [Finite S] (hp : p ^ 2 = 1) (n : ℕ) :
    Module.finrank R (lengthGrading R p S n) = (Nat.card S).choose n := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT S
  have := Fintype.ofFinite S
  rw [Module.finrank_eq_nat_card_basis ((basis hp).decompositionPiece (fun A : Finset S ↦ #A)
    (lengthGrading R p S) (fun A ↦ by simpa using orderedProd_mem_lengthGrading A) n),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_finset_len]

/-! ### The quantum grading -/

section Quantum

variable [Fintype S]

variable (R p S) in
/-- The **quantum grading** of the skew exterior algebra on `c` circles: products of `b` generators
have degree `c - 2 * b`. -/
noncomputable def quantumGrading : InternalGrading R (SkewExteriorAlgebra R p S) ℤ :=
  .ofDecomposition (coarsenGrading (lengthGrading R p S) fun b ↦ (Fintype.card S - 2 * b : ℤ))

/-- The quantum piece of degree `j` is spanned by the pieces of the lengths `b` with
`c - 2 * b = j`. -/
theorem quantumGrading_piece (j : ℤ) :
    (quantumGrading R p S).piece j =
      coarsenGrading (lengthGrading R p S) (fun b ↦ (Fintype.card S - 2 * b : ℤ)) j := by
  rw [quantumGrading, InternalGrading.ofDecomposition_piece]

/-- The quantum piece of degree `c - 2 * b` is the piece of length `b`. -/
@[simp]
theorem quantumGrading_piece_card_sub (b : ℕ) :
    (quantumGrading R p S).piece (Fintype.card S - 2 * b) = lengthGrading R p S b := by
  rw [quantumGrading_piece]
  exact coarsenGrading_apply_of_injective _ (fun a b h ↦ by simpa using h) b

/-- The unit has quantum degree `c`, the number of circles. -/
theorem one_mem_quantumGrading_piece : 1 ∈ (quantumGrading R p S).piece (Fintype.card S) := by
  have h := SetLike.one_mem_graded (lengthGrading R p S)
  rw [← quantumGrading_piece_card_sub] at h
  simpa using h

/-- The generators have quantum degree `c - 2`, for `c` the number of circles. -/
theorem gen_mem_quantumGrading_piece (i : S) :
    gen R p i ∈ (quantumGrading R p S).piece (Fintype.card S - 2) := by
  have h : gen R p i ∈ lengthGrading R p S 1 := mem_wordSpan_self (gen R p) _ i
  rw [← quantumGrading_piece_card_sub] at h
  simpa using h

/-- Products are additive for the quantum degree minus the number of circles. -/
theorem mul_mem_quantumGrading_piece {i j : ℤ} {x y : SkewExteriorAlgebra R p S}
    (hx : x ∈ (quantumGrading R p S).piece i) (hy : y ∈ (quantumGrading R p S).piece j) :
    x * y ∈ (quantumGrading R p S).piece (i + j - Fintype.card S) := by
  rw [quantumGrading_piece] at hx hy
  refine coarsenGrading_induction hx (fun a ha x hx ↦ ?_) (by simp) fun x z hx hz ↦ by
    rw [add_mul]; exact add_mem hx hz
  refine coarsenGrading_induction hy (fun b hb y hy ↦ ?_) (by simp) fun y z hy hz ↦ by
    rw [mul_add]; exact add_mem hy hz
  rw [show i + j - Fintype.card S = Fintype.card S - 2 * ((a + b : ℕ) : ℤ) by push_cast; omega,
    quantumGrading_piece_card_sub]
  exact SetLike.mul_mem_graded hx hy

/-- For `p ^ 2 = 1` an element has quantum degree `j` exactly when only ordered monomials of `b`
generators with `c - 2 * b = j` occur in it. -/
theorem mem_quantumGrading_piece_iff [LinearOrder S] (hp : p ^ 2 = 1) {j : ℤ}
    {x : SkewExteriorAlgebra R p S} :
    x ∈ (quantumGrading R p S).piece j ↔
      ∀ A, (basis hp).repr x A ≠ 0 → (Fintype.card S - 2 * #A : ℤ) = j := by
  refine (quantumGrading R p S).mem_piece_iff_repr (basis hp) (fun A ↦ Fintype.card S - 2 * #A)
    fun A ↦ ?_
  rw [quantumGrading_piece_card_sub, basis_apply]
  exact orderedProd_mem_lengthGrading A

end Quantum

end TauCeti.Khovanov.SkewExteriorAlgebra
