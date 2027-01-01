/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.BarSum
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Module

/-!
# The signed sum over the rotations of a word, and the Hochschild boundary

On words, the Hochschild boundary of a chain with initial letter `c` and remaining letters `w` is
`List.hochschildSum c w`. It has the products of adjacent letters of `w`, the product of `c` and the
first letter of `w`, and the cyclic product of the last letter of `w` and `c`. Connes' operator is
the signed sum `List.cyclicSum c w` over the rotations of `c :: w`. Both are operators on functions
of a word with values in an abelian group, as in `TauCeti.Data.List.BarSum`.

## Main definitions

* `List.cyclicSum c w F`: the signed sum of `F` over the rotations of `c :: w`.
* `List.hochschildSum c w K`: the Hochschild boundary of `c :: w`.

## Main statements

* `List.cyclicSum_elimLast`: moving the last letter to the front is a rotation.
* `List.cyclicSum_barSum`: the sum over rotations takes the bar boundary to the Hochschild boundary.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.1 and 2.1.
-/

public section

namespace List

variable {α β M N G : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike G M N]
  [AddMonoidHomClass G M N]

/-! ### The signed sum over rotations -/

/-- The signed sum of `F` over the rotations `p ++ c :: s` of the word `c :: w`, for the
decompositions `w = s ++ p`. The sign is that of the rotation. -/
def cyclicSum (c : α) (w : List α) (F : List α → M) : M :=
  splitSum (fun s p ↦ (-1 : ℤ) ^ (w.length * p.length) • F (p ++ c :: s)) w

/-- The signed sum over the rotations of `c :: w`, as a sum over decompositions of `w`. -/
theorem cyclicSum_eq_splitSum (c : α) (w : List α) (F : List α → M) :
    cyclicSum c w F = splitSum (fun s p ↦ (-1 : ℤ) ^ (w.length * p.length) • F (p ++ c :: s)) w :=
  (rfl)

/-- The signed sum over the rotations of `c :: w`, with a sign not depending on `w`. -/
private theorem cyclicSum_eq (c : α) (w : List α) (F : List α → M) : cyclicSum c w F =
    splitSum (fun s p ↦ (-1 : ℤ) ^ ((s.length + p.length) * p.length) • F (p ++ c :: s)) w :=
  splitSum_congr fun s p h ↦ by rw [← h, length_append]

/-- A word with one letter has one rotation. -/
@[simp]
theorem cyclicSum_nil (c : α) (F : List α → M) : cyclicSum c [] F = F [c] := by
  simp [cyclicSum]

/-- The signed sum over rotations depends only on the values at the rotations. -/
theorem cyclicSum_congr {c : α} {w : List α} {F G : List α → M}
    (h : ∀ s p, s ++ p = w → F (p ++ c :: s) = G (p ++ c :: s)) :
    cyclicSum c w F = cyclicSum c w G :=
  splitSum_congr fun s p hsp ↦ by rw [h s p hsp]

/-- The signed sum over rotations is additive in the function. -/
theorem cyclicSum_add (c : α) (w : List α) (F G : List α → M) :
    cyclicSum c w (fun t ↦ F t + G t) = cyclicSum c w F + cyclicSum c w G := by
  simp only [cyclicSum, smul_add, splitSum_add]

/-- The signed sum over rotations commutes with subtraction of functions. -/
theorem cyclicSum_sub (c : α) (w : List α) (F G : List α → M) :
    cyclicSum c w (fun t ↦ F t - G t) = cyclicSum c w F - cyclicSum c w G := by
  simp only [cyclicSum, smul_sub, splitSum_sub]

/-- The signed sum over rotations commutes with integer multiples of functions. -/
theorem cyclicSum_zsmul (c : α) (w : List α) (n : ℤ) (F : List α → M) :
    cyclicSum c w (fun t ↦ n • F t) = n • cyclicSum c w F := by
  simp only [cyclicSum, smul_comm _ n, splitSum_zsmul]

/-- The signed sum over rotations of the zero function vanishes. -/
@[simp]
theorem cyclicSum_zero (c : α) (w : List α) : cyclicSum c w (fun _ ↦ (0 : M)) = 0 := by
  simp [cyclicSum]

/-- An additive map commutes with the signed sum over rotations. -/
theorem map_cyclicSum (f : G) (c : α) (w : List α) (F : List α → M) :
    f (cyclicSum c w F) = cyclicSum c w (fun t ↦ f (F t)) := by
  simp only [cyclicSum, map_splitSum, map_zsmul]

/-- The signed sum over rotations is natural in the alphabet. -/
theorem cyclicSum_map (f : β → α) (c : β) (w : List β) (F : List α → M) :
    cyclicSum (f c) (w.map f) F = cyclicSum c w (fun t ↦ F (t.map f)) := by
  simp [cyclicSum, splitSum_map]

/-- Two signed sums over rotations can be interchanged. -/
theorem cyclicSum_comm (c : α) (d : β) (w : List α) (w' : List β) (K : List α → List β → M) :
    cyclicSum c w (fun X ↦ cyclicSum d w' (K X)) =
      cyclicSum d w' (fun Y ↦ cyclicSum c w (fun X ↦ K X Y)) := by
  simp only [cyclicSum, splitSum_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- The bar boundary can be interchanged with a signed sum over rotations of another word. -/
theorem barSum_cyclicSum_comm [Mul α] (X : List α) (c : β) (w : List β)
    (K : List α → List β → M) :
    barSum X (fun X' ↦ cyclicSum c w (K X')) =
      cyclicSum c w (fun Y ↦ barSum X fun X' ↦ K X' Y) := by
  have h : cyclicSum c w (fun Y X' ↦ K X' Y) = fun X' ↦ cyclicSum c w (K X') :=
    funext fun X' ↦ map_cyclicSum (Pi.evalAddMonoidHom _ X') c w fun Y X' ↦ K X' Y
  rw [← h]
  simpa only [barSumHom_apply] using map_cyclicSum (barSumHom X) c w fun Y X' ↦ K X' Y

/-- A function of the last letter of the first word of a decomposition gives the same sum as the
function of the first letter of the second word. -/
private theorem splitSum_elimLast_eq_elimHead (A : List α → α → List α → M) (w : List α) :
    splitSum (fun s p ↦ elimLast (fun d s' ↦ A s' d p) s) w =
      splitSum (fun s p ↦ elimHead (fun d p' ↦ A s d p') p) w := by
  induction w generalizing A with
  | nil => simp
  | cons a w ih =>
    have h₁ : splitSum (fun s p ↦ elimLast (fun d s' ↦ A s' d p) (a :: s)) w =
        A [] a w + splitSum (fun s p ↦ elimLast (fun d s' ↦ A (a :: s') d p) s) w := by
      cases w with
      | nil => simp
      | cons b w => simp [splitSum_cons]
    rw [splitSum_cons, h₁, ih (fun s ↦ A (a :: s)), splitSum_cons]
    simp

/-- For a function of the first letter `d` and the remaining letters, moving `d` to the end of the
word is a rotation, and changes the signed sum over rotations by its sign. -/
theorem cyclicSum_elimLast (c : α) (w : List α) (K : α → List α → M) :
    cyclicSum c w (elimLast K) = (-1 : ℤ) ^ w.length • cyclicSum c w (elimHead K) := by
  set n := w.length with hn
  have hL (s p : List α) : (-1 : ℤ) ^ (n * p.length) • elimLast K (p ++ c :: s) =
      elimLast (fun d s' ↦ (-1 : ℤ) ^ (n * p.length) • K d (p ++ c :: s')) s +
        if s = [] then (-1 : ℤ) ^ (n * p.length) • K c p else 0 := by
    rcases eq_nil_or_concat' s with rfl | ⟨s, d, rfl⟩
    · simp
    · rw [elimLast_concat, ite_eq_right (by simp), add_zero, ← cons_append, ← append_assoc,
        elimLast_concat]
  have hR (s p : List α) : (-1 : ℤ) ^ n • (-1 : ℤ) ^ (n * p.length) • elimHead K (p ++ c :: s) =
      elimHead (fun d p' ↦ (-1 : ℤ) ^ (n * p'.length) • K d (p' ++ c :: s)) p +
        if p = [] then (-1 : ℤ) ^ n • K c s else 0 := by
    cases p with
    | nil => simp
    | cons d p =>
      have h : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n * (p.length + 1)) = (-1 : ℤ) ^ (n * p.length) := by
        rw [← pow_add]; exact neg_one_pow_congr (by grind)
      simp [smul_smul, h]
  have hs (Z : List α → M) : splitSum (fun s p ↦ if s = [] then Z p else 0) w = Z w := by
    cases w <;> simp [splitSum_cons]
  have hp (Z : List α → M) : splitSum (fun s p ↦ if p = [] then Z s else 0) w = Z w := by
    rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp [splitSum_concat]
  rw [cyclicSum, cyclicSum, ← splitSum_zsmul]
  simp only [← hn, hL, hR, splitSum_add, hs, hp,
    splitSum_elimLast_eq_elimHead fun s d p ↦ (-1 : ℤ) ^ (n * p.length) • K d (p ++ c :: s)]
  have hnn : (-1 : ℤ) ^ (n * n) = (-1) ^ n := neg_one_pow_congr (by grind)
  rw [hnn]

/-- If a function of the first letter vanishes at the letters of `w`, then only the rotation of
`c :: w` starting with `c` contributes to its signed sum. -/
theorem cyclicSum_elimHead_eq {c : α} {w : List α} {K : α → List α → M}
    (h : ∀ d ∈ w, ∀ t, K d t = 0) : cyclicSum c w (elimHead K) = K c w := by
  rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩
  · simp
  · have h₀ : splitSum (fun s p ↦ (-1 : ℤ) ^ ((w ++ [d]).length * (p ++ [d]).length) •
        elimHead K (p ++ [d] ++ c :: s)) w = splitSum (fun _ _ ↦ 0) w := by
      refine splitSum_congr fun s p hw ↦ ?_
      cases p with
      | nil => simp [h d]
      | cons e p => rw [cons_append, cons_append, elimHead_cons, h e (by simp [← hw]), smul_zero]
    rw [cyclicSum, splitSum_concat, h₀]
    simp

/-! ### The Hochschild boundary of a word -/

section Hochschild

variable [Mul α]

/-- The Hochschild boundary of the word `c :: w` with initial letter `c`, for a function `K` of the
initial letter and the remaining letters. The product of the last letter of `w` and `c` has the sign
of the corresponding rotation. -/
def hochschildSum (c : α) (w : List α) (K : α → List α → M) : M :=
  elimHead (fun d t ↦ K (c * d) t) w - barSum w (K c) +
    (-1 : ℤ) ^ w.length • elimLast (fun d t ↦ K (d * c) t) w

/-- The defining formula of the Hochschild boundary of a word. -/
theorem hochschildSum_def (c : α) (w : List α) (K : α → List α → M) :
    hochschildSum c w K = elimHead (fun d t ↦ K (c * d) t) w - barSum w (K c) +
      (-1 : ℤ) ^ w.length • elimLast (fun d t ↦ K (d * c) t) w :=
  (rfl)

/-- The Hochschild boundary of a word with one letter vanishes. -/
@[simp]
theorem hochschildSum_nil (c : α) (K : α → List α → M) : hochschildSum c [] K = 0 := by
  simp [hochschildSum]

/-- The Hochschild boundary of `c :: w` depends only on the values at words with one letter less. -/
theorem hochschildSum_congr {c : α} {w : List α} {K L : α → List α → M}
    (h : ∀ d t, t.length + 1 = w.length → K d t = L d t) :
    hochschildSum c w K = hochschildSum c w L := by
  rw [hochschildSum, hochschildSum, barSum_congr fun t ht ↦ h c t ht]
  congr 2
  · cases w with
    | nil => simp
    | cons d w => simpa using h _ w (by simp)
  · rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩
    · simp
    · rw [elimLast_concat, elimLast_concat, h _ w (by simp)]

/-- An additive map commutes with the Hochschild boundary of a word. -/
theorem map_hochschildSum (f : G) (c : α) (w : List α) (K : α → List α → M) :
    f (hochschildSum c w K) = hochschildSum c w (fun d t ↦ f (K d t)) := by
  have h₁ (L : α → List α → M) : f (elimHead L w) = elimHead (fun d t ↦ f (L d t)) w := by
    cases w <;> simp
  have h₂ (L : α → List α → M) : f (elimLast L w) = elimLast (fun d t ↦ f (L d t)) w := by
    rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp
  rw [hochschildSum, map_add, map_sub, map_zsmul, h₁, h₂, map_barSum, hochschildSum]

/-- The Hochschild boundary of a word is additive in the function. -/
theorem hochschildSum_add (c : α) (w : List α) (K L : α → List α → M) :
    hochschildSum c w (fun d t ↦ K d t + L d t) = hochschildSum c w K + hochschildSum c w L := by
  have h₁ : elimHead (fun d t ↦ K (c * d) t + L (c * d) t) w =
      elimHead (fun d t ↦ K (c * d) t) w + elimHead (fun d t ↦ L (c * d) t) w := by
    cases w <;> simp
  have h₂ : elimLast (fun d t ↦ K (d * c) t + L (d * c) t) w =
      elimLast (fun d t ↦ K (d * c) t) w + elimLast (fun d t ↦ L (d * c) t) w := by
    rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp
  rw [hochschildSum, hochschildSum, hochschildSum, barSum_add, h₁, h₂]
  module

/-- The Hochschild boundary of a word for the zero function vanishes. -/
@[simp]
theorem hochschildSum_zero (c : α) (w : List α) : hochschildSum c w (fun _ _ ↦ (0 : M)) = 0 := by
  simpa using (map_hochschildSum (0 : M →+ M) c w fun _ _ ↦ 0).symm

/-- The Hochschild boundary of a word commutes with integer multiples of functions. -/
theorem hochschildSum_zsmul (c : α) (w : List α) (n : ℤ) (K : α → List α → M) :
    hochschildSum c w (fun d t ↦ n • K d t) = n • hochschildSum c w K :=
  (map_hochschildSum (zsmulAddGroupHom n) c w K).symm

/-- The Hochschild boundary of a word commutes with subtraction of functions. -/
theorem hochschildSum_sub (c : α) (w : List α) (K L : α → List α → M) :
    hochschildSum c w (fun d t ↦ K d t - L d t) = hochschildSum c w K - hochschildSum c w L :=
  eq_sub_of_add_eq (by simp [← hochschildSum_add])

/-- The Hochschild boundary of a word is natural for maps of the letters `g`, and `g₀` for the
initial letter, which are compatible with products. -/
theorem hochschildSum_map [Mul β] (g g₀ : β → α) (hg : ∀ x y, g (x * y) = g x * g y)
    (hl : ∀ x y, g₀ (x * y) = g₀ x * g y) (hr : ∀ x y, g₀ (x * y) = g x * g₀ y) (c : β)
    (w : List β) (K : α → List α → M) :
    hochschildSum (g₀ c) (w.map g) K = hochschildSum c w (fun d t ↦ K (g₀ d) (t.map g)) := by
  have h₁ : elimHead (fun d t ↦ K (g₀ c * d) t) (w.map g) =
      elimHead (fun d t ↦ K (g₀ (c * d)) (t.map g)) w := by
    cases w <;> simp [hl]
  have h₂ : elimLast (fun d t ↦ K (d * g₀ c) t) (w.map g) =
      elimLast (fun d t ↦ K (g₀ (d * c)) (t.map g)) w := by
    rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp [hr]
  rw [hochschildSum, hochschildSum, h₁, h₂, barSum_map g hg, length_map]

/-- **The signed sum over rotations takes the bar boundary to the Hochschild boundary.** -/
theorem cyclicSum_barSum (c : α) (w : List α) (F : List α → M) :
    cyclicSum c w (fun t ↦ barSum t F) = hochschildSum c w (fun d t ↦ cyclicSum d t F) := by
  -- the products of `c` and the next letter, which is the first letter of `w`
  have h₁ : splitSum (fun s p ↦ (-1 : ℤ) ^ (w.length * p.length + p.length) •
      elimHead (fun d t ↦ F (p ++ c * d :: t)) s) w =
        elimHead (fun d t ↦ cyclicSum (c * d) t F) w := by
    cases w with
    | nil => simp
    | cons d w =>
      rw [splitSum_cons, elimHead_nil, smul_zero, zero_add, elimHead_cons, cyclicSum]
      refine splitSum_congr fun s p _ ↦ ?_
      rw [elimHead_cons, length_cons, neg_one_pow_congr (n := w.length * p.length) (by grind)]
  -- the products of the letter before `c`, which is the last letter of `w`, and `c`
  have h₂ : splitSum (fun s p ↦ (-1 : ℤ) ^ (w.length * p.length + p.length + 1) •
      elimLast (fun d t ↦ F (t ++ d * c :: s)) p) w =
        (-1 : ℤ) ^ w.length • elimLast (fun d t ↦ cyclicSum (d * c) t F) w := by
    rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩
    · simp
    · rw [splitSum_concat, elimLast_nil, smul_zero, add_zero, elimLast_concat, cyclicSum,
        ← splitSum_zsmul]
      refine splitSum_congr fun s p _ ↦ ?_
      simp only [elimLast_concat, length_append, length_singleton, smul_smul, ← pow_add]
      exact congrArg (· • _) (neg_one_pow_congr (by grind))
  have h₃ : barSum w (fun t ↦ cyclicSum c t F) = splitSum (fun s p ↦
      barSum s (fun t ↦ (-1 : ℤ) ^ ((t.length + p.length) * p.length) • F (p ++ c :: t)) +
      (-1 : ℤ) ^ s.length • barSum p (fun t ↦
        (-1 : ℤ) ^ ((s.length + t.length) * t.length) • F (t ++ c :: s))) w := by
    rw [← barSum_splitSum]; exact barSum_congr fun t _ ↦ cyclicSum_eq c t F
  rw [hochschildSum, ← h₁, ← h₂, h₃, cyclicSum, ← splitSum_sub, ← splitSum_add]
  refine splitSum_congr fun s p h ↦ ?_
  have hl : w.length = s.length + p.length := by rw [← h, length_append]
  have h₄ : barSum s (fun t ↦ (-1 : ℤ) ^ ((t.length + p.length) * p.length) • F (p ++ c :: t)) =
      (-1 : ℤ) ^ (w.length * p.length + p.length) • barSum s (fun t ↦ F (p ++ c :: t)) := by
    rw [← barSum_zsmul]
    exact barSum_congr fun t ht ↦ congrArg (· • _) (neg_one_pow_congr (by grind))
  have h₅ : (-1 : ℤ) ^ s.length • barSum p (fun t ↦
      (-1 : ℤ) ^ ((s.length + t.length) * t.length) • F (t ++ c :: s)) =
      (-1 : ℤ) ^ (w.length * p.length + 1) • barSum p (fun t ↦ F (t ++ c :: s)) := by
    rw [← barSum_zsmul, ← barSum_zsmul]
    refine barSum_congr fun t ht ↦ ?_
    rw [smul_smul, ← pow_add]
    exact congrArg (· • _) (neg_one_pow_congr (by grind))
  rw [h₄, h₅, barSum_append_cons, barSum_cons]
  module

end Hochschild

end List
