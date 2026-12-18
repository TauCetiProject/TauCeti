/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RtPolynomial
import Mathlib.Data.Set.Finite.List

/-!
# Distinguished subexpressions and tilde-R polynomials

A Boolean mask chooses a subexpression of a Coxeter word. Both lists store the last
position first, so `CoxeterSystem.maskProd` multiplies the chosen reflections in the
order of the reversed word. A mask is `CoxeterSystem.Distinguished` if it has the right
length and never omits a right descent of the product so far.

* `CoxeterSystem.finite_distinguishedMasks` proves that for a fixed word only finitely
  many distinguished masks give a prescribed product, even in an infinite Coxeter group.
* `CoxeterSystem.bijOn_cons_distinguishedMasks` describes the possible prefixes for
  each choice at the last position.
* `CoxeterSystem.deodhar` expresses any family satisfying `TauCeti.RtConditions`, in
  particular `CoxeterSystem.rtPolynomial`, as a sum over distinguished masks of a
  reduced word. The exponent counts omissions even when selected reflections cancel.
* `CoxeterSystem.distinguishedMasks_iji_one_of_ne` identifies both masks for the identity
  on a word `s t s` with distinct simple reflections.

## References

* V. V. Deodhar, *On some geometric aspects of Bruhat orderings. I. A finer decomposition
  of Bruhat cells*, Invent. Math. 79 (1985), 499–511.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Proposition 5.3.6 and Theorem 5.3.7, pp. 145–147, for the combinatorial formula.
-/

public section

open Polynomial TauCeti

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Pair the lists from their heads, ignoring any unpaired tail. Multiply the letters
selected by `true` in reverse order. -/
def maskProd : List B → List Bool → W
  | i :: ω, b :: m => maskProd ω m * (if b then cs.simple i else 1)
  | _, _ => 1

/-- An empty word contributes no reflections. -/
@[simp] theorem maskProd_nil_left (m : List Bool) : cs.maskProd [] m = 1 := by
  simp [maskProd]

/-- An empty mask selects no reflections. -/
@[simp] theorem maskProd_nil_right (ω : List B) : cs.maskProd ω [] = 1 := by
  cases ω <;> simp [maskProd]

/-- The last bit decides whether to multiply the prefix product by the last reflection. -/
@[simp] theorem maskProd_cons (i : B) (ω : List B) (b : Bool) (m : List Bool) :
    cs.maskProd (i :: ω) (b :: m) = cs.maskProd ω m * (if b then cs.simple i else 1) := by
  rw [maskProd]

/-- A distinguished mask matches the word in length and selects every reflection
that is a right descent of the preceding selected product. -/
def Distinguished : List B → List Bool → Prop
  | [], [] => True
  | i :: ω, b :: m => Distinguished ω m ∧
      (b = false → ¬cs.IsRightDescent (cs.maskProd ω m) i)
  | _, _ => False

/-- Only the empty mask is distinguished on the empty word. -/
@[simp] theorem distinguished_nil_left (m : List Bool) : cs.Distinguished [] m ↔ m = [] := by
  cases m <;> simp [Distinguished]

/-- Only the empty word admits the empty mask. -/
@[simp] theorem distinguished_nil_right (ω : List B) : cs.Distinguished ω [] ↔ ω = [] := by
  cases ω <;> simp [Distinguished]

/-- A distinguished prefix can omit the last letter precisely at an ascent. -/
@[simp] theorem distinguished_cons (i : B) (ω : List B) (b : Bool) (m : List Bool) :
    cs.Distinguished (i :: ω) (b :: m) ↔ cs.Distinguished ω m ∧
      (b = false → ¬cs.IsRightDescent (cs.maskProd ω m) i) := by
  rw [Distinguished]

variable {cs} in
/-- A distinguished mask makes one choice per letter. -/
theorem Distinguished.length_eq {ω : List B} {m : List Bool}
    (h : cs.Distinguished ω m) : m.length = ω.length := by
  induction ω generalizing m with
  | nil => simp [(cs.distinguished_nil_left m).mp h]
  | cons i ω ih =>
    cases m with
    | nil => simp at h
    | cons b m => simp [ih ((cs.distinguished_cons i ω b m).mp h).1]

/-- The distinguished masks on `ω` whose selected product is `u`. -/
def distinguishedMasks (ω : List B) (u : W) : Set (List Bool) :=
  {m | cs.Distinguished ω m ∧ cs.maskProd ω m = u}

/-- A mask belongs to the set exactly when it is distinguished and has the prescribed product. -/
@[simp] theorem mem_distinguishedMasks {ω : List B} {u : W} {m : List Bool} :
    m ∈ cs.distinguishedMasks ω u ↔ cs.Distinguished ω m ∧ cs.maskProd ω m = u := by
  rw [distinguishedMasks, Set.mem_ofPred_eq]

/-- For a fixed word, the distinguished masks with a given product form a finite set,
even in an infinite Coxeter group. -/
theorem finite_distinguishedMasks (ω : List B) (u : W) : (cs.distinguishedMasks ω u).Finite :=
  (List.finite_length_eq Bool ω.length).subset fun _ hm ↦
    (cs.mem_distinguishedMasks.mp hm).1.length_eq

/-- On the empty word the empty mask contributes exactly at the identity. -/
@[simp] theorem distinguishedMasks_nil (u : W) [Decidable (u = 1)] :
    cs.distinguishedMasks [] u = if u = 1 then {[]} else ∅ := by
  ext m
  split <;> simp_all [eq_comm]

/-- The possible prefix products and descent condition for a prescribed last bit. -/
theorem cons_mem_distinguishedMasks {i : B} {ω : List B} {u : W} {b : Bool} {m : List Bool} :
    b :: m ∈ cs.distinguishedMasks (i :: ω) u ↔
      m ∈ cs.distinguishedMasks ω (if b then u * cs.simple i else u) ∧
        (b = false → ¬cs.IsRightDescent u i) := by
  cases b
  · grind [mem_distinguishedMasks, distinguished_cons, maskProd_cons]
  · simp [← eq_mul_inv_iff_mul_eq]

/-- Prefix bijections for the choice `b` at the last letter `i`. Selection changes the required
prefix product to `u * cs.simple i`. Omission keeps `u` and requires an ascent there. -/
theorem bijOn_cons_distinguishedMasks (i : B) (ω : List B) (u : W) (b : Bool) :
    Set.BijOn (List.cons b)
      (cs.distinguishedMasks ω (if b then u * cs.simple i else u) ∩
        {_m | b = false → ¬cs.IsRightDescent u i})
      (cs.distinguishedMasks (i :: ω) u ∩ {m | m.headD false = b}) := by
  refine Set.BijOn.mk ?_ List.cons_injective.injOn ?_
  · simp [Set.MapsTo, cs.cons_mem_distinguishedMasks]
  rintro (_ | ⟨a, m⟩) ⟨hm, ha⟩
  · simp at hm
  · simp only [Set.mem_ofPred_eq, List.headD_cons] at ha
    subst a
    apply Set.mem_image_of_mem
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using cs.cons_mem_distinguishedMasks.mp hm

/-- For distinct simple reflections `s, t`, exactly two distinguished masks on `s t s`
give the identity. Their weights are `X³` and `X`, respectively. -/
theorem distinguishedMasks_iji_one_of_ne {i j : B} (hij : i ≠ j) :
    cs.distinguishedMasks [i, j, i] 1 =
      {[false, false, false], [true, false, true]} := by
  ext m
  by_cases h : m.length = 3
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h
    cases a <;> cases b <;> cases c <;>
      simp [isRightDescent_iff, mul_eq_one_iff_eq_inv, cs.simple_injective.eq_iff, hij,
        hij.symm]
  · grind [mem_distinguishedMasks, → Distinguished.length_eq]

/-- **Deodhar's formula** for the tilde-R polynomials. Each distinguished mask with
product `u` on a reduced word contributes one power of `X` per omitted reflection. -/
theorem deodhar (Rt : W → W → ℕ[X]) (h : RtConditions cs Rt) (ω : List B)
    (hω : cs.IsReduced ω.reverse) (u : W) :
    Rt u (cs.wordProd ω.reverse) =
      ∑ᶠ m : {m : List Bool // m.length = ω.length ∧
        cs.Distinguished ω m ∧ cs.maskProd ω m = u}, X ^ m.val.count false := by
  rw [finsum_subtype_eq_finsum_cond (f := fun m : List Bool ↦ (X : ℕ[X]) ^ m.count false)]
  simp only [← and_assoc, and_iff_right_of_imp Distinguished.length_eq]
  rw [isReduced_reverse_iff] at hω
  simp only [← mem_distinguishedMasks, wordProd_reverse]
  induction ω generalizing u with
  | nil =>
    classical
    by_cases hu : u = 1 <;> simp [h.apply_one, hu]
  | cons i ω ih =>
    have hd := cs.isRightDescent_inv_iff.mpr hω.isLeftDescent_wordProd_cons
    specialize ih (by simpa using hω.drop 1)
    -- Split by the last bit and reindex each part by its prefix.
    rw [← finsum_mem_inter_add_sdiff {m | m.headD false = true}
      (cs.finite_distinguishedMasks (i :: ω) u), Set.sdiff_eq, Set.compl_ofPred]
    simp only [Bool.not_eq_true]
    rw [← finsum_mem_eq_of_bijOn _ (cs.bijOn_cons_distinguishedMasks i ω u true) (fun _ _ ↦ rfl),
      ← finsum_mem_eq_of_bijOn _ (cs.bijOn_cons_distinguishedMasks i ω u false) (fun _ _ ↦ rfl)]
    by_cases hu : cs.IsRightDescent u i
    · rw [h.descent u _ i hd hu]
      simp [wordProd_cons, ih, hu]
    · rw [h.ascent u _ i hd hu]
      simpa [wordProd_cons, ih, hu, pow_succ'] using
        mul_finsum_mem (s := cs.distinguishedMasks ω u) (fun m ↦ X ^ m.count false) (X : ℕ[X])

end CoxeterSystem
