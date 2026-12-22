/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Nat.Choose.Monotone
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Bollobás's set-pairs inequality

Let `A i` and `B i`, for `i` in a finite index set, be finite sets such that `A i` and `B i` are
disjoint for every `i`, while `A i` meets `B j` whenever `i ≠ j`. Bollobás's inequality says that
`∑ i, 1 / C(#(A i) + #(B i), #(A i)) ≤ 1`. In particular, if every `A i` has at most `a` elements
and every `B i` has at most `b` elements, there are at most `C(a + b, a)` indices.

The bound `C(a + b, a)` survives when the indices are linearly ordered and `A i` is only required
to meet `B j` for `i < j`: this is Frankl's skew set-pairs theorem. Its proof is linear-algebraic,
while Bollobás's inequality is proved by counting.

## Main results

* `Finset.sum_inv_choose_le_one`: Bollobás's inequality for pairs indexed by a finset.
* `Fintype.sum_inv_choose_le_one`: the same for pairs indexed by a finite type, such as `Fin m`.
* `Finset.card_le_choose_of_card_le`: at most `C(a + b, a)` pairs when every `A i` has at most `a`
  and every `B i` at most `b` elements.
* `Finset.card_le_choose_of_skew`: the skew set-pairs theorem, for pairs indexed by a finset of a
  linearly ordered type.
* `Fintype.card_le_choose_of_skew`: the same for pairs indexed by a finite linearly ordered type,
  such as `Fin m`.
* `Fintype.card_le_card_of_card_inter_eq_one`: if moreover `A i` and `B j` meet in exactly one
  element for `i ≠ j`, there are at most as many pairs as elements, unless there is exactly one.

## Implementation notes

For the skew theorem we use the polynomial form of Lovász's general-position argument rather than
exterior products. The elements of the sets are labelled by distinct nonzero rationals `t x`. To
`A i` we attach the homogeneous polynomial `∏ x ∈ A i, ∑ r, t x ^ r • X r` of degree `#(A i)` in
the `l + 1` variables `X 0, …, X l`, padded to degree `k`; to `B j` we attach the coefficient
vector of `∏ b ∈ B j, (X - t b)`. The value of the first at the second vanishes exactly when
`A i` meets `B j`, so the polynomials are linearly independent by a triangular argument, in the
space of homogeneous polynomials of degree `k` in `l + 1` variables, of dimension `C(k + l, k)`.

## References

* B. Bollobás, *On generalized graphs*, Acta Math. Acad. Sci. Hungar. 16 (1965), 447–452.
* P. Frankl, *An extremal problem for two families of sets*, European J. Combin. 3 (1982),
  125–127.
* L. Lovász, *Flats in matroids and geometric graphs*, in *Combinatorial Surveys*, Academic Press
  (1977), 45–86.
* J. Matoušek, *Thirty-three Miniatures*, Student Mathematical Library 53, AMS (2010),
  Miniature 33.
* J. O'Neill and J. Verstraëte, *Bollobás-type inequalities on set k-tuples*, arXiv:1812.00537,
  Theorem 1.
-/

public section

namespace Finset

variable {𝕜 ι β : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq β]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The averaging identity behind Bollobás's inequality: for disjoint `A` and nonempty `B`
contained in `U`, the weights of the pairs `(A, B \ {x})` over `x ∈ U \ A` add up to `#U` times
the weight of `(A, B)`. -/
private lemma sum_sdiff_inv_choose_add_card_erase [CharZero 𝕜] {U A B : Finset β} (hA : A ⊆ U)
    (hB : B ⊆ U) (hAB : Disjoint A B) (hBne : B.Nonempty) :
    ∑ x ∈ U \ A, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ =
      #U * ((#A + #B).choose #A : 𝕜)⁻¹ := by
  obtain ⟨b, hb⟩ : ∃ b, #B = b + 1 := ⟨#B - 1, by have := hBne.card_pos; omega⟩
  -- Split `U \ A` into `B`, where removing `x` lowers `#B` by one, and `(U \ A) \ B`, where it
  -- changes nothing.
  have hBUA : B ⊆ U \ A := subset_sdiff.mpr ⟨hB, hAB.symm⟩
  have h₁ : ∀ x ∈ B, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ = ((#A + b).choose #A : 𝕜)⁻¹ :=
    fun x hx ↦ by rw [card_erase_of_mem hx, hb, Nat.add_sub_cancel]
  have h₂ : ∀ x ∈ (U \ A) \ B, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ =
      ((#A + #B).choose #A : 𝕜)⁻¹ :=
    fun x hx ↦ by rw [erase_eq_of_notMem (mem_sdiff.1 hx).2]
  rw [← sum_sdiff hBUA, sum_congr rfl h₁, sum_congr rfl h₂]
  -- Counting the terms of the two sums, it remains to see that
  -- `(b + 1) / C(a + b, a) = (a + b + 1) / C(a + b + 1, a)`.
  have key : ((b : 𝕜) + 1) * ((#A + b).choose #A : 𝕜)⁻¹ =
      (#A + (b + 1) : 𝕜) * ((#A + (b + 1)).choose #A : 𝕜)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')]
    have h : (b + 1) * (#A + (b + 1)).choose #A = (#A + (b + 1)) * (#A + b).choose #A := by
      have := Nat.choose_mul_succ_eq (#A + b) #A
      rw [show #A + b + 1 - #A = b + 1 by omega] at this
      rw [← add_assoc, mul_comm, ← this, mul_comm]
    exact_mod_cast h
  simp [← card_sdiff_add_card_eq_card hA, ← card_sdiff_add_card_eq_card hBUA, hb, key]
  ring

/-- **Bollobás's set-pairs inequality.** Let `A i` and `B i`, for `i ∈ s`, be finite sets such
that `A i` and `B i` are disjoint for every `i`, while `A i` meets `B j` whenever `i ≠ j`. Then
the numbers `1 / C(#(A i) + #(B i), #(A i))` add up to at most `1`. -/
theorem sum_inv_choose_le_one (s : Finset ι) (A B : ι → Finset β)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i))
    (hmeet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ B j).Nonempty) :
    ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 := by
  -- Induction on a finite set `U` containing all the sets, generalizing the family.
  suffices h : ∀ (U : Finset β) (s : Finset ι) (B : ι → Finset β), (∀ i ∈ s, A i ⊆ U) →
      (∀ i ∈ s, B i ⊆ U) → (∀ i ∈ s, Disjoint (A i) (B i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ B j).Nonempty) →
      ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 from
    h (s.biUnion fun i ↦ A i ∪ B i) s B
      (fun i hi ↦ subset_union_left.trans (subset_biUnion_of_mem (fun i ↦ A i ∪ B i) hi))
      (fun i hi ↦ subset_union_right.trans (subset_biUnion_of_mem (fun i ↦ A i ∪ B i) hi))
      hdisj hmeet
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  intro s B hA hB hdisj hmeet
  -- If some `B i` is empty, no `A j` with `j ≠ i` can meet it, so `i` is the only index, of
  -- weight `1`.
  by_cases hempty : ∃ i ∈ s, B i = ∅
  · obtain ⟨i, hi, hBi⟩ := hempty
    rw [sum_eq_single_of_mem i hi fun j hj hji ↦ absurd (hmeet j hj i hi hji) (by simp [hBi])]
    simp [hBi]
  have hne : ∀ i ∈ s, (B i).Nonempty :=
    fun i hi ↦ ne_empty_iff_nonempty.mp fun h ↦ hempty ⟨i, hi, h⟩
  obtain rfl | ⟨i₀, hi₀⟩ := s.eq_empty_or_nonempty
  · simp
  have hU : (0 : 𝕜) < #U := by exact_mod_cast card_pos.mpr ((hne i₀ hi₀).mono (hB i₀ hi₀))
  refine le_of_mul_le_mul_left ?_ hU
  calc (#U : 𝕜) * ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹
      = ∑ i ∈ s, ∑ x ∈ U \ A i, ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi ↦ (sum_sdiff_inv_choose_add_card_erase (hA i hi) (hB i hi)
          (hdisj i hi) (hne i hi)).symm
    _ = ∑ x ∈ U, ∑ i ∈ s with x ∉ A i,
          ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ :=
        sum_comm' fun i x ↦ by simp only [mem_sdiff, mem_filter]; tauto
    _ ≤ ∑ x ∈ U, 1 := by
        -- For each `x ∈ U`, the pairs `(A i, B i \ {x})` with `x ∉ A i` lie in `U \ {x}`.
        refine sum_le_sum fun x hx ↦ ih (U.erase x) (erase_ssubset hx) _ _ (fun i hi ↦ ?_)
          (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun i hi j hj hij ↦ ?_ <;> rw [mem_filter] at hi
        · exact subset_erase.mpr ⟨hA i hi.1, hi.2⟩
        · exact erase_subset_erase x (hB i hi.1)
        · exact (hdisj i hi.1).mono_right (erase_subset x (B i))
        · obtain ⟨y, hy⟩ := hmeet i hi.1 j (mem_filter.mp hj).1 hij
          obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
          exact ⟨y, mem_inter.mpr ⟨hyA, mem_erase.mpr ⟨fun h ↦ hi.2 (h ▸ hyA), hyB⟩⟩⟩
    _ = #U * 1 := by simp

/-- If every `A i` has at most `a` and every `B i` at most `b` elements, with `A i` and `B i`
disjoint for every `i` and `A i` meeting `B j` whenever `i ≠ j`, there are at most `C(a + b, a)`
indices. -/
theorem card_le_choose_of_card_le (s : Finset ι) (A B : ι → Finset β) {a b : ℕ}
    (hA : ∀ i ∈ s, #(A i) ≤ a) (hB : ∀ i ∈ s, #(B i) ≤ b)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i))
    (hmeet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ B j).Nonempty) :
    #s ≤ (a + b).choose a := by
  have hpos : (0 : ℚ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  -- Each weight is at least `1 / C(a + b, a)`, since `C(x + y, x)` grows with `x` and `y`.
  have hle : ∀ i ∈ s, (((a + b).choose a : ℕ) : ℚ)⁻¹ ≤ ((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹ :=
    fun i hi ↦ inv_anti₀ (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_add_le_choose_add (hA i hi) (hB i hi))
  have := (sum_le_sum hle).trans (sum_inv_choose_le_one (𝕜 := ℚ) s A B hdisj hmeet)
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hpos] at this
  exact_mod_cast this

end Finset

namespace Fintype

open Finset

variable {𝕜 ι β : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DecidableEq β]
  [Fintype ι]

/-- **Bollobás's set-pairs inequality**, for pairs indexed by a finite type such as `Fin m`. Let
`A i` and `B i` be finite sets such that `A i` and `B i` are disjoint for every `i`, while `A i`
meets `B j` whenever `i ≠ j`. Then the numbers `1 / C(#(A i) + #(B i), #(A i))` add up to at
most `1`. -/
theorem sum_inv_choose_le_one (A B : ι → Finset β) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hmeet : ∀ i j, i ≠ j → (A i ∩ B j).Nonempty) :
    ∑ i, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 :=
  Finset.sum_inv_choose_le_one _ A B (fun i _ ↦ hdisj i) fun i _ j _ ↦ hmeet i j

end Fintype

/-! ### The skew set-pairs theorem -/

namespace Finset

open MvPolynomial

variable {ι β : Type*}

/-- The linear form `∑ r, c ^ r • X r` in the `l + 1` variables `X 0, …, X l`. Evaluated at the
coefficient vector of a polynomial of degree at most `l`, it gives the value of that polynomial
at `c`. -/
private noncomputable def momentForm (l : ℕ) (c : ℚ) : MvPolynomial (Fin (l + 1)) ℚ :=
  ∑ r : Fin (l + 1), C (c ^ (r : ℕ)) * X r

private lemma isHomogeneous_momentForm (l : ℕ) (c : ℚ) : (momentForm l c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun r _ ↦ isHomogeneous_C_mul_X _ r

private lemma aeval_momentForm {l : ℕ} {q : Polynomial ℚ} (hq : q.natDegree ≤ l) (c : ℚ) :
    aeval (fun r : Fin (l + 1) ↦ q.coeff r) (momentForm l c) = q.eval c := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), ← Fin.sum_univ_eq_sum_range]
  simp [momentForm, mul_comm]

/-- The homogeneous polynomial of degree `k` attached to a set `A` with at most `k` elements:
the product of the moment forms of the labels `t x` of its elements, padded with the moment form
of `0`. -/
private noncomputable def skewPoly (l k : ℕ) (t : β → ℚ) (A : Finset β) :
    MvPolynomial (Fin (l + 1)) ℚ :=
  momentForm l 0 ^ (k - #A) * ∏ x ∈ A, momentForm l (t x)

private lemma isHomogeneous_skewPoly {l k : ℕ} (t : β → ℚ) {A : Finset β} (hA : #A ≤ k) :
    (skewPoly l k t A).IsHomogeneous k := by
  have := ((isHomogeneous_momentForm l 0).pow (k - #A)).mul
    (IsHomogeneous.prod A _ (fun _ ↦ 1) fun x _ ↦ isHomogeneous_momentForm l (t x))
  simpa [skewPoly, Nat.sub_add_cancel hA] using this

/-- Evaluated at the coefficients of `∏ b ∈ B, (X - t b)`, the polynomial of `A` vanishes exactly
when `A` meets `B`, provided the labels are nonzero on `B` and separate `A` from `B`. -/
private lemma aeval_skewPoly_eq_zero_iff [DecidableEq β] {l k : ℕ} {t : β → ℚ} {A B : Finset β}
    (hB : #B ≤ l) (ht0 : ∀ b ∈ B, t b ≠ 0) (ht : ∀ x ∈ A, ∀ b ∈ B, t x = t b → x = b) :
    aeval (fun r : Fin (l + 1) ↦ (∏ b ∈ B, (Polynomial.X - Polynomial.C (t b))).coeff r)
      (skewPoly l k t A) = 0 ↔ (A ∩ B).Nonempty := by
  have hq : (∏ b ∈ B, (Polynomial.X - Polynomial.C (t b))).natDegree ≤ l := by simpa using hB
  have h0 : ∏ b ∈ B, (0 - t b) ≠ 0 := prod_ne_zero_iff.mpr fun b hb ↦ by simpa using ht0 b hb
  simp only [skewPoly, map_mul, map_pow, map_prod, aeval_momentForm hq, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff',
    h0, false_and, false_or, prod_eq_zero_iff, sub_eq_zero]
  exact ⟨fun ⟨x, hx, b, hb, hxb⟩ ↦ ⟨x, mem_inter.mpr ⟨hx, ht x hx b hb hxb ▸ hb⟩⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (mem_inter.mp hx).1, x, (mem_inter.mp hx).2, rfl⟩⟩

/-- There are rational labels of the elements of a finite set that are nonzero and distinct. -/
private lemma exists_injOn_ne_zero (U : Finset β) :
    ∃ t : β → ℚ, (∀ x ∈ U, t x ≠ 0) ∧ ∀ x ∈ U, ∀ y ∈ U, t x = t y → x = y := by
  classical
  refine ⟨fun x ↦ if h : x ∈ U then ((U.equivFin ⟨x, h⟩ : ℕ) + 1 : ℚ) else 0,
    fun x hx ↦ by simp only [hx, dite_true]; positivity, fun x hx y hy hxy ↦ ?_⟩
  simpa [hx, hy, Fin.val_inj] using hxy

/-- **The skew set-pairs theorem** (Frankl). Let `A i` and `B i`, for `i` in a finite set `s` of a
linearly ordered type, be finite sets with at most `k` and at most `l` elements, such that `A i`
and `B i` are disjoint for every `i ∈ s` and `A i` meets `B j` whenever `i < j`. Then `s` has at
most `C(k + l, k)` elements.

Unlike `Finset.card_le_choose_of_card_le`, the sets `A j` and `B i` may be disjoint for `i < j`.
-/
theorem card_le_choose_of_skew [DecidableEq β] [LinearOrder ι] (s : Finset ι)
    (A B : ι → Finset β) {k l : ℕ} (hA : ∀ i ∈ s, #(A i) ≤ k) (hB : ∀ i ∈ s, #(B i) ≤ l)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i))
    (hmeet : ∀ i ∈ s, ∀ j ∈ s, i < j → (A i ∩ B j).Nonempty) :
    #s ≤ (k + l).choose k := by
  -- Label the elements of all the sets by distinct nonzero rationals `t x`. The polynomial of
  -- `A i`, a homogeneous polynomial of degree `k` in `l + 1` variables, evaluated at the
  -- coefficients of `∏ b ∈ B j, (X - t b)`, vanishes exactly when `A i` meets `B j`.
  let U := s.biUnion fun i ↦ A i ∪ B i
  have hAU : ∀ i ∈ s, A i ⊆ U := fun i hi ↦
    subset_union_left.trans (subset_biUnion_of_mem (fun i ↦ A i ∪ B i) hi)
  have hBU : ∀ i ∈ s, B i ⊆ U := fun i hi ↦
    subset_union_right.trans (subset_biUnion_of_mem (fun i ↦ A i ∪ B i) hi)
  obtain ⟨t, ht0, ht⟩ := exists_injOn_ne_zero U
  let v : s → homogeneousSubmodule (Fin (l + 1)) ℚ k := fun i ↦
    ⟨skewPoly l k t (A i), isHomogeneous_skewPoly t (hA i i.property)⟩
  let f : s → Module.Dual ℚ (homogeneousSubmodule (Fin (l + 1)) ℚ k) := fun j ↦
    (aeval fun r : Fin (l + 1) ↦
      (∏ b ∈ B j, (Polynomial.X - Polynomial.C (t b))).coeff r).toLinearMap ∘ₗ
      Submodule.subtype _
  have hf : ∀ i j : s, f j (v i) = 0 ↔ (A i ∩ B j).Nonempty := fun i j ↦ by
    simpa [f, v] using aeval_skewPoly_eq_zero_iff (hB j j.property)
      (fun b hb ↦ ht0 b (hBU j j.property hb))
      fun x hx b hb ↦ ht x (hAU i i.property hx) b (hBU j j.property hb)
  -- Ordering the indices backwards, the forms `f j` and the polynomials `v i` are triangular.
  have hli : LinearIndependent ℚ v :=
    LinearIndependent.of_dual_eq_zero_of_not_lt v f (fun i : s ↦ OrderDual.toDual i.val)
      (fun j i hji hnlt ↦ (hf i j).mpr <| hmeet i i.property j j.property <|
        lt_of_le_of_ne (not_lt.mp hnlt) (Subtype.coe_ne_coe.mpr hji.symm))
      fun i ↦ by
        rw [Ne, hf, not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty]
        exact hdisj i i.property
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, show l + 1 + k - 1 = k + l by omega] at this

end Finset

namespace Fintype

open Finset

variable {ι β : Type*} [DecidableEq β] [Fintype ι] [LinearOrder ι]

/-- **The skew set-pairs theorem** (Frankl), for pairs indexed by a finite linearly ordered type
such as `Fin m`. Let `A i` and `B i` be finite sets with at most `k` and at most `l` elements,
such that `A i` and `B i` are disjoint for every `i` and `A i` meets `B j` whenever `i < j`. Then
there are at most `C(k + l, k)` indices. -/
theorem card_le_choose_of_skew (A B : ι → Finset β) {k l : ℕ} (hA : ∀ i, #(A i) ≤ k)
    (hB : ∀ i, #(B i) ≤ l) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hmeet : ∀ i j, i < j → (A i ∩ B j).Nonempty) :
    Fintype.card ι ≤ (k + l).choose k :=
  Finset.card_le_choose_of_skew univ A B (fun i _ ↦ hA i) (fun i _ ↦ hB i) (fun i _ ↦ hdisj i)
    fun i _ j _ ↦ hmeet i j

open Matrix in
omit [LinearOrder ι] in
/-- Let `A i` and `B i`, for `i` in a finite type `ι`, be finite sets of a finite type `β` such
that `A i` and `B i` are disjoint for every `i`, while `A i` and `B j` meet in exactly one element
whenever `i ≠ j`. Unless `ι` has exactly one element, there are at most as many indices as elements
of `β`. -/
theorem card_le_card_of_card_inter_eq_one [Fintype β] (A B : ι → Finset β)
    (hdisj : ∀ i, Disjoint (A i) (B i)) (hone : ∀ i j, i ≠ j → #(A i ∩ B j) = 1)
    (hι : Fintype.card ι ≠ 1) : Fintype.card ι ≤ Fintype.card β := by
  classical
  let M : Matrix ι β ℚ := of fun i ↦ (A i : Set β).indicator 1
  let N : Matrix β ι ℚ := of fun x j ↦ (B j : Set β).indicator 1 x
  have hMN : M * N = (-1 : ℚ) • 1 + vecMulVec 1 1 := by
    ext i j
    -- each entry of `M * N` is the dot product of two characteristic vectors
    have he : (M * N) i j = #(A i ∩ B j) := by
      rw [← indicator_one_dotProduct_indicator_one]
      simp only [M, N, Matrix.mul_apply, of_apply, dotProduct]
    rw [he]
    by_cases hij : i = j
    · simp [hij, disjoint_iff_inter_eq_empty.1 (hdisj j)]
    · simp [hone i j hij, one_apply_ne hij]
  have hdet : (M * N).det ≠ 0 := by
    rw [hMN, det_smul_one_add_vecMulVec, one_dotProduct_one]
    -- `det (J - I) = (-1) ^ n + n * (-1) ^ (n - 1)` vanishes only for `n = 1`
    rcases hn : Fintype.card ι with _ | _ | n
    · simp
    · exact absurd hn hι
    · refine ne_of_eq_of_ne ?_ (mul_ne_zero (pow_ne_zero (n + 1) (neg_ne_zero.2 one_ne_zero))
        (Nat.cast_add_one_ne_zero (R := ℚ) n))
      push_cast [Nat.add_sub_cancel]
      ring
  exact (rank_of_det_ne_zero hdet).symm.trans_le <|
    (rank_mul_le_left M N).trans (rank_le_card_width M)

end Fintype
