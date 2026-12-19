/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure

/-!
# The slicing of a bounded t-structure

Let `t` be a t-structure on a pretriangulated category `C`, with heart `A`. Its *slices* are the
properties of objects `t.slice φ` indexed by real phases `φ`: for an integer `n` the slice
`t.slice n` is the shifted heart `A⟦n - 1⟧`, and the slices of non-integer phases consist of the
zero objects. With this indexing the heart is the slice of phase `1`, matching the convention
that objects of the heart of a stability condition have phases in `(0, 1]`.

The slices satisfy the shift axiom and the hom-vanishing axiom of a slicing for every t-structure.
When `t` is bounded, every object `X` has a Harder–Narasimhan filtration with respect to them: the
filtration by the truncations `τ_{< m} X`, whose nonzero factors are the shifted cohomology
objects of `X`. So a bounded t-structure gives a slicing `t.slicing`, Bridgeland's slicing of a
bounded heart, and it needs no octahedral axiom. The stability condition attached to a bounded
heart and a stability function on it has a slicing that refines this one, splitting each slice
`A⟦n - 1⟧` by phase into `(n - 1, n]`.

For `t` bounded, the objects of `t.slicing ht` with phases in a set `I` containing exactly one
integer `n` form the slice `t.slice n`. When `C` is triangulated, so that the slicing has
t-structures `(t.slicing ht).tStructure a`, these come back to `t` with its degrees moved by `⌊a⌋`:
the heart at `a` is the slice of the one integer phase `⌊a⌋ + 1` in `(a, a + 1]`, the t-structure
at any `a ∈ [0, 1)` is `t` itself, and `a ↦ (t.slicing ht).tStructure a` is not injective.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.slice`: the phase slices of a t-structure.
* `CategoryTheory.Triangulated.TStructure.slicing`: the slicing of a bounded t-structure, with
  `(t.slicing ht).P = t.slice`.

## Main results

* `CategoryTheory.Triangulated.TStructure.slice_intCast`,
  `CategoryTheory.Triangulated.TStructure.slice_one`: the slice of an integer phase `n` is the
  heart shifted by `n - 1`, and the slice of phase `1` is the heart.
* `CategoryTheory.Triangulated.TStructure.exists_hnFiltration_slice`: an object `X` with
  `X ≥ a` and `X ≤ b` has a Harder–Narasimhan filtration with phases in `[1 - b, 1 - a]`.
* `CategoryTheory.Triangulated.TStructure.interval_slicing_eq_slice`: the objects of `t.slicing ht`
  with phases in a set whose one integer is `n` form `t.slice n`.
* `CategoryTheory.Triangulated.TStructure.heart_tStructure_slicing`: the heart of the t-structure
  at `a` of `t.slicing ht` is `t.slice (⌊a⌋ + 1)`.
* `CategoryTheory.Triangulated.TStructure.tStructure_slicing_le`,
  `CategoryTheory.Triangulated.TStructure.tStructure_slicing_ge`: that t-structure is `t` with its
  degrees moved by `⌊a⌋`; `CategoryTheory.Triangulated.TStructure.tStructure_slicing_of_mem_Ico`:
  for `a ∈ [0, 1)` it is `t`;
  `CategoryTheory.Triangulated.TStructure.not_injective_tStructure_slicing`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 3.2 (the filtration of an object by its cohomology objects) and the proof of
  Proposition 5.3.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated ZeroObject TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The phase slices of a t-structure `t`, indexed by real phases. For an integer `n`, `t.slice n`
is the shifted heart `t.heart⟦n - 1⟧`, made of the objects `X` with `X ≤ 1 - n` and `X ≥ 1 - n`
(`slice_intCast_iff`, `slice_intCast`); for a phase that is not an integer it consists of the
zero objects (`slice_iff_isZero`). The heart itself is `t.slice 1` (`slice_one`). -/
def slice (φ : ℝ) : ObjectProperty C :=
  fun X ↦ IsZero X ∨ ∃ n : ℤ, (n : ℝ) = φ ∧ t.IsLE X (1 - n) ∧ t.IsGE X (1 - n)

/-- An object lies in `t.slice φ` when it is zero, or when `φ` is an integer `n` and the object is
both `≤ 1 - n` and `≥ 1 - n`. -/
lemma slice_iff (φ : ℝ) (X : C) :
    t.slice φ X ↔ IsZero X ∨ ∃ n : ℤ, (n : ℝ) = φ ∧ t.IsLE X (1 - n) ∧ t.IsGE X (1 - n) :=
  Iff.rfl

/-- For an integer phase `n`, the slice `t.slice n` consists of the objects that are both `≤ 1 - n`
and `≥ 1 - n`. -/
@[simp]
lemma slice_intCast_iff (n : ℤ) (X : C) :
    t.slice n X ↔ t.IsLE X (1 - n) ∧ t.IsGE X (1 - n) := by
  refine ⟨?_, fun h ↦ Or.inr ⟨n, rfl, h⟩⟩
  rintro (hX | ⟨m, hm, h⟩)
  · exact ⟨t.isLE_of_isZero hX _, t.isGE_of_isZero hX _⟩
  · obtain rfl : m = n := mod_cast hm
    exact h

/-- For an integer phase `n`, the slice `t.slice n` is the heart shifted by `n - 1`: an object `X`
lies in it exactly when `X⟦1 - n⟧` lies in the heart. -/
lemma slice_intCast (n : ℤ) : t.slice n = t.heart.shift (1 - n) := by
  ext X
  rw [slice_intCast_iff, ObjectProperty.prop_shift_iff, mem_heart_iff,
    t.isLE_shift_iff X (1 - n) (1 - n) 0, t.isGE_shift_iff X (1 - n) (1 - n) 0]

/-- The slice of phase `1` is the heart. -/
@[simp]
lemma slice_one : t.slice 1 = t.heart := by
  rw [← Int.cast_one, slice_intCast, sub_self, ObjectProperty.shift_zero]

/-- A slice of a phase that is not an integer consists of the zero objects. -/
lemma slice_iff_isZero {φ : ℝ} (hφ : ∀ n : ℤ, (n : ℝ) ≠ φ) (X : C) :
    t.slice φ X ↔ IsZero X := by
  refine ⟨?_, Or.inl⟩
  rintro (hX | ⟨n, hn, -⟩)
  · exact hX
  · exact absurd hn (hφ n)

/-- A slice of `t` which holds a nonzero object has integer phase. -/
lemma exists_intCast_eq_of_slice {φ : ℝ} {X : C} (h : t.slice φ X) (hX : ¬ IsZero X) :
    ∃ n : ℤ, (n : ℝ) = φ := by
  by_contra! hφ
  exact hX ((t.slice_iff_isZero hφ _).1 h)

instance (φ : ℝ) : (t.slice φ).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro (hX | ⟨n, hn, _, _⟩)
    · exact Or.inl (hX.of_iso e.symm)
    · exact Or.inr ⟨n, hn, t.isLE_of_iso e _, t.isGE_of_iso e _⟩

instance (φ : ℝ) : (t.slice φ).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, Or.inl (isZero_zero C)⟩

/-- The shift axiom of a slicing for the slices of a t-structure:
`X⟦1⟧ ∈ t.slice (φ + 1) ↔ X ∈ t.slice φ`. -/
lemma slice_shift_one_iff (φ : ℝ) (X : C) : t.slice (φ + 1) (X⟦(1 : ℤ)⟧) ↔ t.slice φ X := by
  have hZ : IsZero (X⟦(1 : ℤ)⟧) ↔ IsZero X :=
    ⟨fun h ↦ IsZero.of_full_of_faithful_of_isZero (shiftFunctor C (1 : ℤ)) _ h,
      (shiftFunctor C (1 : ℤ)).map_isZero⟩
  refine or_congr hZ ⟨?_, ?_⟩
  · rintro ⟨n, hn, _, _⟩
    refine ⟨n - 1, by push_cast; linarith, ?_, ?_⟩
    · exact t.isLE_of_shift X (1 - (n - 1)) 1 (1 - n) (by lia)
    · exact t.isGE_of_shift X (1 - (n - 1)) 1 (1 - n) (by lia)
  · rintro ⟨n, hn, _, _⟩
    refine ⟨n + 1, by push_cast; linarith, ?_, ?_⟩
    · exact t.isLE_shift X (1 - n) 1 (1 - (n + 1)) (by lia)
    · exact t.isGE_shift X (1 - n) 1 (1 - (n + 1)) (by lia)

/-- There are no nonzero morphisms from an object of a slice of a t-structure to an object of a
slice of smaller phase. -/
lemma slice_hom_eq_zero ⦃φ₁ φ₂ : ℝ⦄ (h : φ₂ < φ₁) ⦃A B : C⦄ (hA : t.slice φ₁ A)
    (hB : t.slice φ₂ B) (f : A ⟶ B) : f = 0 := by
  rcases hA with hA | ⟨n₁, rfl, _, _⟩
  · exact hA.eq_of_src _ _
  rcases hB with hB | ⟨n₂, rfl, _, _⟩
  · exact hB.eq_of_tgt _ _
  exact t.zero f (1 - n₁) (1 - n₂) (by have : n₂ < n₁ := mod_cast h; lia)

/-- The induction behind `exists_hnFiltration_slice`, on a bound `k` for the length `b - a + 1` of
the range of degrees. -/
private lemma exists_hnFiltration_slice_aux (a : ℤ) (k : ℕ) (X : C) (b : ℤ) (hk : b - a < k)
    (hXa : t.IsGE X a) (hXb : t.IsLE X b) :
    ∃ F : HNFiltration t.slice X, ∀ i, F.phase i ∈ Set.Icc (1 - b : ℝ) (1 - a) := by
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
    · refine ⟨F.snoc T.mor₁ T.mor₂ T.mor₃ hT ((t.slice_intCast_iff (1 - b) _).2 ?_) hZ ?_, ?_⟩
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
with respect to the slices of `t` all of whose phases lie in `[1 - b, 1 - a]` (Bridgeland,
Lemma 3.2: the filtration of `X` by its cohomology objects). -/
lemma exists_hnFiltration_slice (X : C) (a b : ℤ) [t.IsGE X a] [t.IsLE X b] :
    ∃ F : HNFiltration t.slice X, ∀ i, F.phase i ∈ Set.Icc (1 - b : ℝ) (1 - a) :=
  t.exists_hnFiltration_slice_aux a (b - a + 1).toNat X b (by lia) inferInstance inferInstance

/-- The slicing of a bounded t-structure `t` (Bridgeland, Lemma 3.2 and the proof of
Proposition 5.3): its slices are `t.slice`, so that the slice of an integer phase `n` is the
shifted heart `t.heart⟦n - 1⟧`, the slice of phase `1` is the heart, and the slices of
non-integer phases are zero. -/
def slicing (ht : ∀ X, t.bounded X) : Slicing C where
  P := t.slice
  isClosedUnderIsomorphisms _ := inferInstance
  containsZero _ := inferInstance
  shift_iff := t.slice_shift_one_iff
  hom_eq_zero := t.slice_hom_eq_zero
  nonempty_hnFiltration X := by
    obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := ht X
    obtain ⟨F, -⟩ := t.exists_hnFiltration_slice X a b
    exact ⟨F⟩

/-- The slices of the slicing of a bounded t-structure are its slices `t.slice`. -/
@[simp]
lemma slicing_P (ht : ∀ X, t.bounded X) : (t.slicing ht).P = t.slice := (rfl)

/-- For the slicing of a bounded t-structure `t`, the objects with phases in a set `I` whose one
integer is `n` form the slice `t.slice n`. -/
theorem interval_slicing_eq_slice (ht : ∀ X, t.bounded X) {I : Set ℝ} {n : ℤ} (hn : (n : ℝ) ∈ I)
    (hI : ∀ m : ℤ, (m : ℝ) ∈ I → m = n) : (t.slicing ht).interval I = t.slice n := by
  rw [← slicing_P t ht, ← Slicing.interval_singleton]
  refine le_antisymm (fun X hX ↦ ?_)
    ((t.slicing ht).interval_mono (Set.singleton_subset_iff.2 hn))
  obtain ⟨F, hF⟩ := (t.slicing ht).interval_iff.1 hX
  refine (t.slicing ht).interval_iff.2 ⟨F, fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := t.exists_intCast_eq_of_slice
    (by simpa only [slicing_P] using F.mem_factor i) (F.not_isZero_factor i)
  have hmI := hF i
  rw [← hm] at hmI
  rw [Set.mem_singleton_iff, ← hm, hI m hmI]

section TStructure

variable [IsTriangulated C] (ht : ∀ X, t.bounded X)

/-- For the slicing of a bounded t-structure `t`, the heart of its t-structure at `a` is the
slice `t.slice (⌊a⌋ + 1)`, the shifted heart of `t` in the one integer phase of `(a, a + 1]`. -/
theorem heart_tStructure_slicing (a : ℝ) :
    ((t.slicing ht).tStructure a).heart = t.slice ((⌊a⌋ + 1 : ℤ) : ℝ) := by
  rw [Slicing.heart_tStructure]
  refine t.interval_slicing_eq_slice ht ⟨?_, ?_⟩ fun m hm ↦ ?_
  · exact_mod_cast Int.lt_floor_add_one a
  · exact_mod_cast add_le_add_left (Int.floor_le a) 1
  · have h : ⌊a⌋ = m - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hm.2], by
      push_cast; linarith [hm.1]⟩
    lia

/-- For the slicing of a bounded t-structure `t`, the t-structure at any `a ∈ [0, 1)` is `t`
itself. -/
theorem tStructure_slicing_of_mem_Ico {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    (t.slicing ht).tStructure a = t :=
  eq_of_heart_le _ ((t.slicing ht).bounded_tStructure a) (by
    rw [heart_tStructure_slicing, Int.floor_eq_zero_iff.2 ha, zero_add, Int.cast_one, slice_one])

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

end CategoryTheory.Triangulated.TStructure
