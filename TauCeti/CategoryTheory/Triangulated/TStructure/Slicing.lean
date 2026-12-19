/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.OfHeart
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart

/-!
# The slicing of a bounded t-structure

Let `t` be a t-structure on a pretriangulated category `C`. The slices `t.heart.slice φ` of its
heart (`CategoryTheory.ObjectProperty.slice`) are indexed by real phases `φ`: for an integer `n`
the slice `t.heart.slice n` is the shifted heart `t.heart⟦n - 1⟧`, made of the objects `X` with
`X ≤ 1 - n` and `X ≥ 1 - n`, and the slices of non-integer phases consist of the zero objects.
With this indexing the heart is the slice of phase `1`, matching the convention that objects of
the heart of a stability condition have phases in `(0, 1]`.

The heart satisfies the two conditions of Bridgeland's Lemma 3.2. There are no nonzero morphisms
`X⟦k₁⟧ ⟶ Y⟦k₂⟧` for `X` and `Y` in the heart and integers `k₁ > k₂`. When `t` is bounded, every
object `X` has a Harder–Narasimhan filtration with respect to the slices of the heart: the
filtration by the truncations `τ_{< m} X`, whose nonzero factors are the shifted cohomology
objects of `X`. So a bounded t-structure gives a slicing `t.slicing`, Bridgeland's slicing of a
bounded heart, and it needs no octahedral axiom. The stability condition attached to a bounded
heart and a stability function on it has a slicing that refines this one, splitting each slice
`t.heart⟦n - 1⟧` by phase into `(n - 1, n]`.

For `t` bounded, the objects of `t.slicing ht` with phases in a set containing exactly one
integer `n` form the slice `t.heart.slice n`. When `C` is triangulated, so that the slicing has
t-structures `(t.slicing ht).tStructure a`, these come back to `t` with its degrees moved by `⌊a⌋`:
the heart at `a` is the slice of the one integer phase `⌊a⌋ + 1` in `(a, a + 1]`, the t-structure
at any `a ∈ [0, 1)` is `t` itself, and `a ↦ (t.slicing ht).tStructure a` is not injective.

Conversely, in a triangulated category an isomorphism-closed property of objects containing the
zero objects and satisfying the two conditions is the heart of a bounded t-structure, the
t-structure at `0` of the slicing `TauCeti.Slicing.ofHeart`. Both directions together are
Bridgeland's Lemma 3.2, `CategoryTheory.Triangulated.TStructure.exists_bounded_heart_eq_iff`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.slicing`: the slicing of a bounded t-structure, with
  `(t.slicing ht).P = t.heart.slice`.

## Main results

* `CategoryTheory.Triangulated.TStructure.heart_slice_intCast_iff`: the slice of the heart of an
  integer phase `n` is made of the objects that are both `≤ 1 - n` and `≥ 1 - n`.
* `CategoryTheory.Triangulated.TStructure.hom_eq_zero_of_heart`: `Hom(X⟦k₁⟧, Y⟦k₂⟧) = 0` for `X`
  and `Y` in the heart and `k₁ > k₂`.
* `CategoryTheory.Triangulated.TStructure.exists_hnFiltration_slice`: an object `X` with
  `X ≥ a` and `X ≤ b` has a Harder–Narasimhan filtration with respect to the slices of the heart
  with phases in `[1 - b, 1 - a]`.
* `CategoryTheory.Triangulated.TStructure.interval_slicing_eq_slice`: the objects of
  `t.slicing ht` with phases in a set whose one integer is `n` form `t.heart.slice n`.
* `CategoryTheory.Triangulated.TStructure.heart_tStructure_slicing`: the heart of the t-structure
  at `a` of `t.slicing ht` is `t.heart.slice (⌊a⌋ + 1)`.
* `CategoryTheory.Triangulated.TStructure.tStructure_slicing_le`,
  `CategoryTheory.Triangulated.TStructure.tStructure_slicing_ge`: that t-structure is `t` with its
  degrees moved by `⌊a⌋`; `CategoryTheory.Triangulated.TStructure.tStructure_slicing_of_mem_Ico`:
  for `a ∈ [0, 1)` it is `t`;
  `CategoryTheory.Triangulated.TStructure.not_injective_tStructure_slicing`.
* `CategoryTheory.Triangulated.TStructure.exists_bounded_heart_eq_iff`: Bridgeland's Lemma 3.2,
  an isomorphism-closed property of objects containing the zero objects is the heart of a bounded
  t-structure exactly when it satisfies the two conditions.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 3.2, and §5, Proposition 5.3.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- For an integer phase `n`, the slice `t.heart.slice n` of the heart consists of the objects
that are both `≤ 1 - n` and `≥ 1 - n`. -/
@[simp]
lemma heart_slice_intCast_iff (n : ℤ) (X : C) :
    t.heart.slice n X ↔ t.IsLE X (1 - n) ∧ t.IsGE X (1 - n) := by
  rw [ObjectProperty.slice_intCast, ObjectProperty.prop_shift_iff, mem_heart_iff,
    t.isLE_shift_iff X (1 - n) (1 - n) 0, t.isGE_shift_iff X (1 - n) (1 - n) 0]

/-- Bridgeland's condition (a) of Lemma 3.2 for the heart of a t-structure: there are no nonzero
morphisms `X⟦k₁⟧ ⟶ Y⟦k₂⟧` for `X` and `Y` in the heart and integers `k₁ > k₂`. -/
lemma hom_eq_zero_of_heart ⦃k₁ k₂ : ℤ⦄ (h : k₂ < k₁) ⦃X Y : C⦄ (hX : t.heart X)
    (hY : t.heart Y) (f : X⟦k₁⟧ ⟶ Y⟦k₂⟧) : f = 0 := by
  obtain ⟨_, _⟩ := (t.mem_heart_iff X).1 hX
  obtain ⟨_, _⟩ := (t.mem_heart_iff Y).1 hY
  have := t.isLE_shift X 0 k₁ (-k₁)
  have := t.isGE_shift Y 0 k₂ (-k₂)
  exact t.zero f (-k₁) (-k₂) (neg_lt_neg h)

/-- The induction behind `exists_hnFiltration_slice`, on a bound `k` for the length `b - a + 1` of
the range of degrees. -/
private lemma exists_hnFiltration_slice_aux (a : ℤ) (k : ℕ) (X : C) (b : ℤ) (hk : b - a < k)
    (hXa : t.IsGE X a) (hXb : t.IsLE X b) :
    ∃ F : HNFiltration t.heart.slice X, ∀ i, F.phase i ∈ Set.Icc (1 - b : ℝ) (1 - a) := by
  induction k generalizing X b with
  | zero => exact ⟨.ofIsZero (t.isZero X b a (by lia)), fun i ↦ i.elim0⟩
  | succ k ih =>
    by_cases hab : b < a
    · exact ⟨.ofIsZero (t.isZero X b a hab), fun i ↦ i.elim0⟩
    let T := (t.triangleLTGE b).obj X
    have hT : T ∈ distTriang C := t.triangleLTGE_distinguished b X
    have h₁ : t.IsLE T.obj₁ (b - 1) := by dsimp [T]; infer_instance
    have h₃ : t.IsGE T.obj₃ b := by dsimp [T]; infer_instance
    have h₁' : t.IsGE T.obj₁ a := t.isGE₁ T hT a hXa (t.isGE_of_ge _ (a - 1) b (by lia))
    have h₃' : t.IsLE T.obj₃ b := by
      have := t.isLE_shift T.obj₁ (b - 1) 1 (b - 2)
      have h : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) b := t.isLE_of_le _ (b - 2) b
      exact t.isLE₂ _ (rot_of_distTriang _ hT) b hXb h
    obtain ⟨F, hF⟩ := ih T.obj₁ (b - 1) (by lia) h₁' h₁
    by_cases hZ : IsZero T.obj₃
    · have := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
      exact ⟨F.ofIso (asIso T.mor₁),
        fun i ↦ Set.Icc_subset_Icc (by push_cast; linarith) le_rfl (hF i)⟩
    · refine ⟨F.snoc T.mor₁ T.mor₂ T.mor₃ hT ((t.heart_slice_intCast_iff (1 - b) _).2 ?_) hZ ?_, ?_⟩
      · exact ⟨t.isLE_of_le _ b _ (by lia), t.isGE_of_ge _ _ b (by lia)⟩
      · intro i
        have := (hF i).1
        push_cast at this ⊢
        linarith
      · intro i
        rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
        · have := hF i
          simp only [HNFiltration.snoc_phase, Fin.snoc_castSucc, Set.mem_Icc] at this ⊢
          push_cast at this
          constructor <;> linarith
        · simp only [HNFiltration.snoc_phase, Fin.snoc_last, Set.mem_Icc]
          push_cast
          constructor <;> linarith [show (a : ℝ) ≤ b by exact_mod_cast not_lt.mp hab]

/-- An object `X` with `X ≥ a` and `X ≤ b` for a t-structure `t` has a Harder–Narasimhan filtration
with respect to the slices of the heart of `t` all of whose phases lie in `[1 - b, 1 - a]`
(Bridgeland, Lemma 3.2: the filtration of `X` by its cohomology objects). -/
lemma exists_hnFiltration_slice (X : C) (a b : ℤ) [t.IsGE X a] [t.IsLE X b] :
    ∃ F : HNFiltration t.heart.slice X, ∀ i, F.phase i ∈ Set.Icc (1 - b : ℝ) (1 - a) :=
  t.exists_hnFiltration_slice_aux a (b - a + 1).toNat X b (by lia) inferInstance inferInstance

/-- Bridgeland's condition (b) of Lemma 3.2 for the heart of a t-structure: every bounded object
has a Harder–Narasimhan filtration with respect to the slices of the heart. -/
lemma nonempty_hnFiltration_heart_slice {E : C} (hE : t.bounded E) :
    Nonempty (HNFiltration t.heart.slice E) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hE
  obtain ⟨F, -⟩ := t.exists_hnFiltration_slice E a b
  exact ⟨F⟩

/-- The slicing of a bounded t-structure `t` (Bridgeland, Lemma 3.2, and §5, Proposition 5.3): its
slices are the slices `t.heart.slice` of the heart, so that the slice of an integer phase `n` is
the shifted heart `t.heart⟦n - 1⟧`, the slice of phase `1` is the heart, and the slices of
non-integer phases are zero. -/
def slicing (ht : ∀ X, t.bounded X) : Slicing C :=
  .ofHeart t.heart t.hom_eq_zero_of_heart fun E ↦ t.nonempty_hnFiltration_heart_slice (ht E)

/-- The slicing of a bounded t-structure is `TauCeti.Slicing.ofHeart` of its heart. -/
lemma slicing_def (ht : ∀ X, t.bounded X) :
    t.slicing ht = .ofHeart t.heart t.hom_eq_zero_of_heart fun E ↦
      t.nonempty_hnFiltration_heart_slice (ht E) :=
  (rfl)

/-- The slices of the slicing of a bounded t-structure are the slices `t.heart.slice` of its
heart. -/
@[simp]
lemma slicing_P (ht : ∀ X, t.bounded X) : (t.slicing ht).P = t.heart.slice := by
  rw [slicing_def, Slicing.ofHeart_P]

/-- For the slicing of a bounded t-structure `t`, the objects with phases in a set `I` whose one
integer is `n` form the slice `t.heart.slice n`. -/
theorem interval_slicing_eq_slice (ht : ∀ X, t.bounded X) {I : Set ℝ} {n : ℤ} (hn : (n : ℝ) ∈ I)
    (hI : ∀ m : ℤ, (m : ℝ) ∈ I → m = n) : (t.slicing ht).interval I = t.heart.slice n := by
  rw [slicing_def, Slicing.interval_ofHeart _ _ _ hn hI]

section TStructure

variable [IsTriangulated C] (ht : ∀ X, t.bounded X)

/-- For the slicing of a bounded t-structure `t`, the heart of its t-structure at `a` is the
slice `t.heart.slice (⌊a⌋ + 1)`, the shifted heart of `t` in the one integer phase of
`(a, a + 1]`. -/
theorem heart_tStructure_slicing (a : ℝ) :
    ((t.slicing ht).tStructure a).heart = t.heart.slice ((⌊a⌋ + 1 : ℤ) : ℝ) := by
  rw [slicing_def, Slicing.heart_tStructure_ofHeart]

/-- For the slicing of a bounded t-structure `t`, the t-structure at any `a ∈ [0, 1)` is `t`
itself. -/
theorem tStructure_slicing_of_mem_Ico {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    (t.slicing ht).tStructure a = t :=
  eq_of_heart_le _ ((t.slicing ht).bounded_tStructure a) (by
    rw [heart_tStructure_slicing, Int.floor_eq_zero_iff.2 ha, zero_add, Int.cast_one,
      ObjectProperty.slice_one])

/-- For the slicing of a bounded t-structure `t`, the t-structure at the fractional part of any
`a` is `t`. -/
theorem tStructure_slicing_fract (a : ℝ) : (t.slicing ht).tStructure (Int.fract a) = t :=
  t.tStructure_slicing_of_mem_Ico ht ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩

/-- The t-structure at `a` of the slicing of a bounded t-structure `t` has the aisles of `t` with
their degrees moved by `⌊a⌋`. -/
theorem tStructure_slicing_le (a : ℝ) (n : ℤ) :
    ((t.slicing ht).tStructure a).le n = t.le (n - ⌊a⌋) := by
  conv_lhs => rw [← Int.fract_add_floor a]
  rw [Slicing.tStructure_add_intCast_le, tStructure_slicing_fract]

/-- The t-structure at `a` of the slicing of a bounded t-structure `t` has the coaisles of `t`
with their degrees moved by `⌊a⌋`. -/
theorem tStructure_slicing_ge (a : ℝ) (n : ℤ) :
    ((t.slicing ht).tStructure a).ge n = t.ge (n - ⌊a⌋) := by
  conv_lhs => rw [← Int.fract_add_floor a]
  rw [Slicing.tStructure_add_intCast_ge, tStructure_slicing_fract]

/-- For the slicing of a bounded t-structure `t`, `a ↦ (t.slicing ht).tStructure a` is not
injective: the t-structures at `0` and at `1 / 2` are both `t`. -/
theorem not_injective_tStructure_slicing : ¬ Function.Injective (t.slicing ht).tStructure :=
  fun h ↦ by
    have := h ((t.tStructure_slicing_of_mem_Ico ht (a := 0) (by norm_num)).trans
      (t.tStructure_slicing_of_mem_Ico ht (a := 1 / 2) (by norm_num)).symm)
    norm_num at this

end TStructure

/-- **Bridgeland's Lemma 3.2.** In a triangulated category, an isomorphism-closed property of
objects `A` containing the zero objects is the heart of a bounded t-structure exactly when
(a) `Hom(X⟦k₁⟧, Y⟦k₂⟧) = 0` for `X, Y ∈ A` and integers `k₁ > k₂`, and (b) every object has a
Harder–Narasimhan filtration with respect to the slices `A.slice` of `A`: a finite filtration by
distinguished triangles whose nonzero factors lie in shifts `A⟦k₁⟧, …, A⟦kₙ⟧` with
`k₁ > ⋯ > kₙ`. Such a t-structure is unique (`eq_of_heart_le`). -/
theorem exists_bounded_heart_eq_iff [IsTriangulated C] (A : ObjectProperty C)
    [A.IsClosedUnderIsomorphisms] [A.ContainsZero] :
    (∃ t : TStructure C, (∀ X, t.bounded X) ∧ t.heart = A) ↔
      (∀ ⦃k₁ k₂ : ℤ⦄, k₂ < k₁ → ∀ ⦃X Y : C⦄, A X → A Y → ∀ f : X⟦k₁⟧ ⟶ Y⟦k₂⟧, f = 0) ∧
        ∀ E : C, Nonempty (HNFiltration A.slice E) := by
  refine ⟨?_, fun ⟨ha, hb⟩ ↦ ⟨_, (Slicing.ofHeart A ha hb).bounded_tStructure 0,
    Slicing.heart_tStructure_zero_ofHeart A ha hb⟩⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨t.hom_eq_zero_of_heart, fun E ↦ t.nonempty_hnFiltration_heart_slice (ht E)⟩

end CategoryTheory.Triangulated.TStructure
