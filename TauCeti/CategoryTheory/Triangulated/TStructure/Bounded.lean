/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

/-!
# Bounded t-structures are determined by their hearts

A t-structure `t` on a pretriangulated category `C` is *bounded* when every object `X` lies in
`t.le n ⊓ t.ge m` for some integers `n` and `m` (Mathlib's `t.bounded`). Such an object is an
iterated extension of shifts of objects of the heart, through the truncation triangles of `t`.
Consequently the coaisles `t.ge n` and the aisles `t.le n` are recovered from the heart, and
a bounded t-structure is determined by its heart (Bridgeland, *Stability conditions on
triangulated categories*, the paragraph before Lemma 3.2). This is what makes a bounded heart
the same datum as a bounded t-structure, as in Bridgeland's Lemma 3.2 and Proposition 5.3.

We prove the stronger statement in which only one of the two t-structures is assumed bounded
and the hearts are only assumed to be contained in one another: if `t` is bounded and
`t.heart ≤ t'.heart`, then `t = t'`. The two inclusions `t.ge n ≤ t'.ge n` and
`t.le n ≤ t'.le n` each use only one half of boundedness, and the reverse inclusions follow
by orthogonality (`CategoryTheory.Triangulated.TStructure.isLE_iff_orthogonal` and
`CategoryTheory.Triangulated.TStructure.isGE_iff_orthogonal`). These comparison
results do not use the octahedral axiom. In a triangulated category the truncation tower
also gives a generation criterion for individual bounded objects.

## Main results

* `CategoryTheory.Triangulated.TStructure.ext`: t-structures with the same aisles and coaisles
  are equal.
* `CategoryTheory.Triangulated.TStructure.eq_of_le_of_ge`: t-structures are equal if the aisles and
  the coaisles of the first are contained in those of the second.
* `CategoryTheory.Triangulated.TStructure.ge_le_ge_of_heart_le`: if every object is bounded
  above for `t` and `t.heart ≤ t'.heart`, then `t.ge n ≤ t'.ge n`.
* `CategoryTheory.Triangulated.TStructure.le_le_le_of_heart_le`: if every object is bounded
  below for `t` and `t.heart ≤ t'.heart`, then `t.le n ≤ t'.le n`.
* `CategoryTheory.Triangulated.TStructure.eq_of_heart_le`: a bounded t-structure whose heart is
  contained in the heart of `t'` is equal to `t'`; in particular, two bounded t-structures with
  the same heart are equal.
* `CategoryTheory.Triangulated.TStructure.onBounded_bounded`: the t-structure `t.onBounded` induced
  on the bounded objects of `t` is bounded.
* `CategoryTheory.Triangulated.TStructure.prop_of_bounded_of_truncLT`: induction on the truncations
  of a bounded object.
* `CategoryTheory.Triangulated.TStructure.prop_of_bounded_of_truncGELT`: a class closed under
  isomorphisms and extensions contains a bounded object if it contains all its graded pieces.
* `CategoryTheory.Triangulated.TStructure.bounded_le_triangEnvelope_heart`: the thick closure
  of the heart under shifts, extensions and retracts contains every bounded object.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  the paragraph before Lemma 3.2.
* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two t-structures with the same aisles `le n` and the same coaisles `ge n` are equal. -/
@[ext]
lemma ext {t t' : TStructure C} (hle : t.le = t'.le) (hge : t.ge = t'.ge) : t = t' := by
  cases t
  cases t'
  cases hle
  cases hge
  rfl

/-- If the aisles and the coaisles of `t` are contained in those of `t'`, then `t = t'`. The reverse
inclusions follow by orthogonality. -/
theorem eq_of_le_of_ge {t t' : TStructure C} (hle : ∀ n, t.le n ≤ t'.le n)
    (hge : ∀ n, t.ge n ≤ t'.ge n) : t = t' := by
  refine ext (funext fun n ↦ le_antisymm (hle n) fun X hX ↦ ?_)
    (funext fun n ↦ le_antisymm (hge n) fun X hX ↦ ?_)
  · -- An object `≤ n` for `t'` has no nonzero maps to objects `≥ n + 1` for `t`, which are
    -- `≥ n + 1` for `t'`.
    rw [t.le_iff_isLE, t.isLE_iff_orthogonal n (n + 1) rfl]
    intro Y f hY
    exact t'.zero_of_isLE_of_isGE f n (n + 1) (by omega) ⟨hX⟩
      ⟨hge (n + 1) Y ((t.ge_iff_isGE Y _).2 hY)⟩
  · rw [t.ge_iff_isGE, t.isGE_iff_orthogonal (n - 1) n (by omega)]
    intro Y f hY
    exact t'.zero_of_isLE_of_isGE f (n - 1) n (by omega)
      ⟨hle (n - 1) Y ((t.le_iff_isLE Y _).2 hY)⟩ ⟨hX⟩

variable (t : TStructure C) {t' : TStructure C}

/-- An object is bounded for `t` when it is `≥ m` and `≤ n` for some integers `m` and `n`. -/
lemma mem_bounded_iff (X : C) : t.bounded X ↔ (∃ m : ℤ, t.IsGE X m) ∧ ∃ n : ℤ, t.IsLE X n :=
  Iff.rfl

/-- If the heart of `t` is contained in that of `t'`, an object which is both `≤ m` and `≥ m`
for `t` is both `≤ m` and `≥ m` for `t'`: its shift by `m` lies in the heart. -/
private lemma isLE_and_isGE_of_heart_le (h : t.heart ≤ t'.heart) (X : C) (m : ℤ)
    [t.IsLE X m] [t.IsGE X m] : t'.IsLE X m ∧ t'.IsGE X m := by
  have hX : t.heart (X⟦m⟧) := (t.mem_heart_iff _).2
    ⟨t.isLE_shift X m m 0 (add_zero m), t.isGE_shift X m m 0 (add_zero m)⟩
  obtain ⟨hle, hge⟩ := (t'.mem_heart_iff _).1 (h _ hX)
  exact ⟨(t'.isLE_shift_iff X m m 0 (add_zero m)).1 hle,
    (t'.isGE_shift_iff X m m 0 (add_zero m)).1 hge⟩

/-- If every object is bounded above for `t` and the heart of `t` is contained in the heart of
`t'`, then every object which is `≥ n` for `t` is `≥ n` for `t'`. -/
lemma ge_le_ge_of_heart_le (ht : ∀ X, t.minus X) (h : t.heart ≤ t'.heart) (n : ℤ) :
    t.ge n ≤ t'.ge n := by
  -- Induction on an upper bound `n + k` of `X`: the truncation triangle `A ⟶ X ⟶ B ⟶ A⟦1⟧`
  -- with `A ≤ n + k` and `B ≥ n + k + 1` has `B` in the shifted heart and `A` covered by
  -- the induction hypothesis.
  suffices H : ∀ (k : ℕ) (X : C), t.IsGE X n → t.IsLE X (n + k) → t'.IsGE X n by
    intro X hX
    obtain ⟨j, hj⟩ := ht X
    exact (t'.ge_iff_isGE X n).2
      (H (j - n).toNat X ((t.ge_iff_isGE X n).1 hX) (t.isLE_of_le X j _ (by omega)))
  intro k
  induction k with
  | zero =>
    intro X _ _
    have : t.IsLE X n := t.isLE_of_le X (n + (0 : ℕ)) n (by simp)
    exact (isLE_and_isGE_of_heart_le t h X n).2
  | succ k ih =>
    intro X hX hX'
    obtain ⟨A, B, hA, hB, f, g, δ, hT⟩ := t.exists_triangle X (n + k) (n + k + 1) rfl
    rw [t.le_iff_isLE] at hA
    rw [t.ge_iff_isGE] at hB
    have hA₁ : t.IsLE (A⟦(1 : ℤ)⟧) (n + k + 1) :=
      have := t.isLE_shift A (n + k) 1 (n + k - 1)
      t.isLE_of_le _ (n + k - 1) _
    have hX₁ : t.IsLE X (n + k + 1) := t.isLE_of_le X (n + (k + 1 : ℕ)) _ (by push_cast; omega)
    have : t.IsLE B (n + k + 1) := t.isLE₂ _ (rot_of_distTriang _ hT) _ hX₁ hA₁
    have hB' : t'.IsGE B n :=
      have := (isLE_and_isGE_of_heart_le t h B (n + k + 1)).2
      t'.isGE_of_ge B n (n + k + 1)
    have hA' : t.IsGE A n := t.isGE₁ _ hT n hX (t.isGE_of_ge B (n - 1) (n + k + 1))
    exact t'.isGE₂ _ hT n (ih A hA' hA) hB'

/-- If every object is bounded below for `t` and the heart of `t` is contained in the heart of
`t'`, then every object which is `≤ n` for `t` is `≤ n` for `t'`. -/
lemma le_le_le_of_heart_le (ht : ∀ X, t.plus X) (h : t.heart ≤ t'.heart) (n : ℤ) :
    t.le n ≤ t'.le n := by
  -- Induction on a lower bound `n - k` of `X`: the truncation triangle `A ⟶ X ⟶ B ⟶ A⟦1⟧`
  -- with `A ≤ n - k - 1` and `B ≥ n - k` has `A` in the shifted heart and `B` covered by the
  -- induction hypothesis.
  suffices H : ∀ (k : ℕ) (X : C), t.IsLE X n → t.IsGE X (n - k) → t'.IsLE X n by
    intro X hX
    obtain ⟨j, hj⟩ := ht X
    exact (t'.le_iff_isLE X n).2
      (H (n - j).toNat X ((t.le_iff_isLE X n).1 hX) (t.isGE_of_ge X _ j (by omega)))
  intro k
  induction k with
  | zero =>
    intro X _ _
    have : t.IsGE X n := t.isGE_of_ge X n (n - (0 : ℕ)) (by simp)
    exact (isLE_and_isGE_of_heart_le t h X n).1
  | succ k ih =>
    intro X hX hX'
    obtain ⟨A, B, hA, hB, f, g, δ, hT⟩ := t.exists_triangle X (n - k - 1) (n - k) (by omega)
    rw [t.le_iff_isLE] at hA
    rw [t.ge_iff_isGE] at hB
    have hX₁ : t.IsGE X (n - k - 1) := t.isGE_of_ge X _ (n - (k + 1 : ℕ)) (by push_cast; omega)
    have : t.IsGE A (n - k - 1) := t.isGE₁ _ hT _ hX₁ (t.isGE_of_ge B _ (n - k))
    have hA' : t'.IsLE A n :=
      have := (isLE_and_isGE_of_heart_le t h A (n - k - 1)).1
      t'.isLE_of_le A (n - k - 1) n
    have hA₁ : t.IsLE (A⟦(1 : ℤ)⟧) n :=
      have := t.isLE_shift A (n - k - 1) 1 (n - k - 2)
      t.isLE_of_le _ (n - k - 2) _
    have : t.IsLE B n := t.isLE₂ _ (rot_of_distTriang _ hT) _ hX hA₁
    exact t'.isLE₂ _ hT n hA' (ih B this hB)

/-- A bounded t-structure `t` whose heart is contained in the heart of a t-structure `t'` is
equal to `t'`. In particular two bounded t-structures with the same heart are equal
(Bridgeland, the paragraph before Lemma 3.2). -/
theorem eq_of_heart_le (ht : ∀ X, t.bounded X) (h : t.heart ≤ t'.heart) : t = t' :=
  eq_of_le_of_ge (t.le_le_le_of_heart_le (fun X ↦ (ht X).1) h)
    (t.ge_le_ge_of_heart_le (fun X ↦ (ht X).2) h)

/-- The t-structure `t.onBounded` induced by `t` on its full subcategory of bounded objects is
bounded: the t-bounds of an object for `t` are its t-bounds there. -/
lemma onBounded_bounded [IsTriangulated C] (X : t.bounded.FullSubcategory) :
    t.onBounded.bounded X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
  exact ⟨⟨a, (t.bounded.tStructure_isGE_iff t X a).2 ha⟩,
    ⟨b, (t.bounded.tStructure_isLE_iff t X b).2 hb⟩⟩

/-- **Induction on truncations.** A class which contains zero and is closed under isomorphisms
contains a bounded object `X` if it contains `τ^{< n + 1} X` whenever it contains `τ^{< n} X`. -/
lemma prop_of_bounded_of_truncLT (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] {X : C} (hX : t.bounded X)
    (hstep : ∀ n : ℤ, P ((t.truncLT n).obj X) → P ((t.truncLT (n + 1)).obj X)) : P X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX
  have H (n : ℤ) (hn : a ≤ n) : P ((t.truncLT n).obj X) := by
    induction n, hn using Int.leInduction with
    | base => exact P.prop_of_isZero (t.isZero_truncLT_obj_of_isGE a X)
    | succ n _ ih => exact hstep n ih
  have := (t.isLE_iff_isIso_truncLTι_app (max a b) _ rfl X).1
    (t.isLE_of_le X b _ (le_max_right _ _))
  exact P.prop_of_iso (asIso ((t.truncLTι (max a b + 1)).app X)) (H _ (by lia))

variable [IsTriangulated C]

/-- A class closed under isomorphisms and extensions contains a bounded object if it contains
each of the object's single-degree truncations. -/
lemma prop_of_bounded_of_truncGELT (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₂] {X : C} (hX : t.bounded X)
    (h : ∀ i : ℤ, P ((t.truncGELT i (i + 1)).obj X)) : P X := by
  -- the truncation of `X` in a degree below its lower bound is zero
  obtain ⟨a, _⟩ := hX.1
  have : P.ContainsZero := ⟨_, (t.truncGE (a - 1)).map_isZero
    (by simpa using t.isZero_truncLT_obj_of_isGE a X), h (a - 1)⟩
  exact t.prop_of_bounded_of_truncLT P hX fun n hn ↦ P.ext_of_isTriangulatedClosed₂ _
    (t.triangleLTLTGELT_distinguished n (n + 1) (by lia) X) hn (h n)

/-- The thick closure of the heart contains every bounded object. -/
lemma bounded_le_triangEnvelope_heart : t.bounded ≤ t.heart.triangEnvelope := by
  intro X hX
  apply t.prop_of_bounded_of_truncGELT _ hX
  intro i
  let Y := (t.truncGELT i (i + 1)).obj X
  have : t.IsLE Y i := t.isLE_of_le Y (i + 1 - 1) i (by lia)
  apply (t.heart.triangEnvelope.prop_shift_iff_of_isStableUnderShift Y i).1
  exact t.heart.le_triangEnvelope _ ((t.mem_heart_iff _).2
    ⟨t.isLE_shift Y i i 0, t.isGE_shift Y i i 0⟩)

end CategoryTheory.Triangulated.TStructure
