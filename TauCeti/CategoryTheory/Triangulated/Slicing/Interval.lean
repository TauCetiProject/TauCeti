/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Phases
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.UpperLower.Basic

/-!
# Interval subcategories of a slicing

Let `s` be a slicing of a pretriangulated category `C` and `I ⊆ ℝ` a set of phases. The interval
subcategory `P(I)` of Bridgeland (*Stability conditions on triangulated categories*, §3) consists
of the objects with a Harder–Narasimhan filtration all of whose phases lie in `I`; it contains
the zero objects, whose filtration has no factors. For `I = (a, a + 1]` it is the heart of a
bounded t-structure (Bridgeland, the paragraph after Lemma 3.4), and the intervals `P((a, ∞))`
and `P((-∞, a])` are the two halves of the truncation of an object at the phase `a`.

## Main definitions

* `TauCeti.Slicing.interval s I`: the objects with a Harder–Narasimhan filtration whose phases
  lie in `I`.

## Main results

* `TauCeti.Slicing.interval_iff_forall_phase_mem`,
  `TauCeti.Slicing.interval_iff_phiMinus_mem_and_phiPlus_mem`: for an order-connected `I`, an
  object lies in `P(I)` exactly when all phases of any one of its Harder–Narasimhan filtrations
  lie in `I`, and, when it is nonzero, exactly when its extreme phases `φ⁻` and `φ⁺` lie in `I`.
* `TauCeti.Slicing.interval_singleton`, `TauCeti.Slicing.interval_empty`: `P({φ}) = P(φ)`, and
  `P(∅)` consists of the zero objects.
* `TauCeti.Slicing.interval_shift_iff`, `TauCeti.Slicing.shift_interval`: for an integer `n`,
  `E⟦n⟧ ∈ P(I)` exactly when `E ∈ P(I - n)`, so the shift by `n` carries `P(I)` onto `P(I + n)`.
* `TauCeti.Slicing.isLeast_interval`: for a nonempty order-connected `I`, `P(I)` is the smallest
  isomorphism-closed property of objects closed under extensions in distinguished triangles and
  containing every slice `P(φ)` with `φ ∈ I` (Bridgeland, the paragraph before Lemma 3.4).
* `TauCeti.Slicing.hom_eq_zero_of_interval`: there are no nonzero maps from `P(I)` to `P(J)`
  when every phase in `I` is larger than every phase in `J`.
* `TauCeti.Slicing.phiPlus_le_phiPlus_of_distTriang`,
  `TauCeti.Slicing.phiMinus_le_phiMinus_of_distTriang`: Bridgeland's Lemma 3.4. In a distinguished
  triangle `A → E → B → A⟦1⟧` of nonzero objects of `P(I)`, for `I` of length at most one,
  `φ⁺(A) ≤ φ⁺(E)` and `φ⁻(E) ≤ φ⁻(B)`.
* `TauCeti.Slicing.extensionProduct_interval_compl`,
  `TauCeti.Slicing.extensionProduct_interval_Ioi_Iic`: in a triangulated category, for an upper
  set `I` of phases, every object is an extension of an object of `P(Iᶜ)` by an object of `P(I)`.
  For `I = (a, ∞)` this is the truncation triangle `E' → E → E'' → E'⟦1⟧` with
  `E' ∈ P((a, ∞))` and `E'' ∈ P((-∞, a])`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraphs before and after Lemma 3.4.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable (s : Slicing C) {I J : Set ℝ} {E : C}

/-- The interval subcategory `P(I)` of a slicing (Bridgeland, §3): the objects with a
Harder–Narasimhan filtration all of whose phases lie in `I`. It contains the zero objects. -/
def interval (I : Set ℝ) : ObjectProperty C :=
  fun E ↦ ∃ F : HNFiltration s.P E, ∀ j, F.phase j ∈ I

/-- `E ∈ P(I)` when `E` has a Harder–Narasimhan filtration all of whose phases lie in `I`. -/
lemma interval_iff : s.interval I E ↔ ∃ F : HNFiltration s.P E, ∀ j, F.phase j ∈ I :=
  Iff.rfl

instance : (s.interval I).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨F, hF⟩ ↦ ⟨F.ofIso e, hF⟩

instance : (s.interval I).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, HNFiltration.ofIsZero (isZero_zero C), fun j ↦ j.elim0⟩

/-- Interval subcategories are monotone in the interval. -/
lemma interval_mono (h : I ⊆ J) : s.interval I ≤ s.interval J :=
  fun _ ⟨F, hF⟩ ↦ ⟨F, fun j ↦ h (hF j)⟩

/-- The largest phase `φ⁺(E)` of a nonzero object of `P(I)` lies in `I`. -/
lemma phiPlus_mem_of_interval (h : s.interval I E) (hE : ¬ IsZero E) : s.phiPlus E ∈ I := by
  obtain ⟨F, hF⟩ := h
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiPlus_eq_phase F]
  exact hF 0

/-- The smallest phase `φ⁻(E)` of a nonzero object of `P(I)` lies in `I`. -/
lemma phiMinus_mem_of_interval (h : s.interval I E) (hE : ¬ IsZero E) : s.phiMinus E ∈ I := by
  obtain ⟨F, hF⟩ := h
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiMinus_eq_phase F]
  exact hF ⊤

/-- For an order-connected set `I`, a nonzero object lies in `P(I)` exactly when its extreme
phases `φ⁻(E)` and `φ⁺(E)` lie in `I`. -/
theorem interval_iff_phiMinus_mem_and_phiPlus_mem [I.OrdConnected] (hE : ¬ IsZero E) :
    s.interval I E ↔ s.phiMinus E ∈ I ∧ s.phiPlus E ∈ I := by
  refine ⟨fun h ↦ ⟨s.phiMinus_mem_of_interval h hE, s.phiPlus_mem_of_interval h hE⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  exact ⟨F, fun j ↦ Set.OrdConnected.out ‹_› h₁ h₂ (s.phase_mem_Icc F j)⟩

/-- For an order-connected set `I`, an object lies in `P(I)` exactly when all phases of a given
Harder–Narasimhan filtration of it lie in `I`. -/
theorem interval_iff_forall_phase_mem [I.OrdConnected] (F : HNFiltration s.P E) :
    s.interval I E ↔ ∀ j, F.phase j ∈ I := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ⟨F, h⟩⟩
  have hE := s.not_isZero_of_n_pos F j.pos
  rw [s.interval_iff_phiMinus_mem_and_phiPlus_mem hE] at h
  exact Set.OrdConnected.out ‹_› h.1 h.2 (s.phase_mem_Icc F j)

/-- The interval subcategory of a single phase `φ` is the slice `P(φ)`. -/
@[simp]
theorem interval_singleton (φ : ℝ) : s.interval {φ} = s.P φ := by
  ext E
  by_cases hE : IsZero E
  · simp only [(s.interval _).prop_of_isZero hE, (s.P φ).prop_of_isZero hE]
  rw [s.interval_iff_phiMinus_mem_and_phiPlus_mem hE, s.P_iff_phiMinus_eq_and_phiPlus_eq hE,
    Set.mem_singleton_iff, Set.mem_singleton_iff]

/-- The slice `P(φ)` is contained in `P(I)` for every `φ ∈ I`. -/
lemma P_le_interval {φ : ℝ} (hφ : φ ∈ I) : s.P φ ≤ s.interval I := by
  rw [← s.interval_singleton φ]
  exact s.interval_mono (Set.singleton_subset_iff.2 hφ)

/-- The interval subcategory of the empty set consists of the zero objects. -/
@[simp]
theorem interval_empty : s.interval ∅ = IsZero := by
  ext E
  refine ⟨fun ⟨F, hF⟩ ↦ F.isZero_of_n_eq_zero (Nat.eq_zero_of_not_pos fun h ↦ hF ⟨0, h⟩),
    fun hE ↦ (s.interval ∅).prop_of_isZero hE⟩

/-- Shifting by an integer `n` moves the interval subcategories by `n`:
`E⟦n⟧ ∈ P(I)` exactly when `E ∈ P(I - n)`, with `I - n` written as the preimage of `I` under
`x ↦ x + n`. -/
theorem interval_shift_iff (n : ℤ) :
    s.interval I (E⟦n⟧) ↔ s.interval ((· + (n : ℝ)) ⁻¹' I) E := by
  have hP (a : ℤ) (φ : ℝ) (X : C) (h : s.P φ X) : s.P (φ + a) (X⟦a⟧) :=
    (s.shift_int_iff φ a X).2 h
  refine ⟨fun ⟨G, hG⟩ ↦ (s.interval _).prop_of_iso (shiftShiftNeg E n)
      ⟨G.shift (-n) (hP _), fun j ↦ ?_⟩,
    fun ⟨F, hF⟩ ↦ ⟨F.shift n (hP _), fun j ↦ hF (j.cast (F.shift_n n (hP _)))⟩⟩
  rw [Set.mem_preimage, HNFiltration.shift_phase_eq_add, Int.cast_neg, neg_add_cancel_right]
  exact hG _

/-- The shift axiom for interval subcategories, as an equality of properties of objects:
`P(I)⟦n⟧ = P(I - n)`, with `I - n` written as the preimage of `I` under `x ↦ x + n`. -/
@[simp]
theorem shift_interval (n : ℤ) : (s.interval I).shift n = s.interval ((· + (n : ℝ)) ⁻¹' I) := by
  ext E
  exact (ObjectProperty.prop_shift_iff _ _ _).trans (s.interval_shift_iff n)

/-- For an order-connected set `I`, the interval subcategory `P(I)` is closed under extensions
in distinguished triangles. -/
instance [I.OrdConnected] : (s.interval I).IsTriangulatedClosed₂ := by
  refine .mk' fun T hT h₁ h₃ ↦ ?_
  by_cases hE : IsZero T.obj₂
  · exact (s.interval I).prop_of_isZero hE
  by_cases hA : IsZero T.obj₁
  · have := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hA
    exact (s.interval I).prop_of_iso (asIso T.mor₂).symm h₃
  by_cases hB : IsZero T.obj₃
  · have := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hB
    exact (s.interval I).prop_of_iso (asIso T.mor₁) h₁
  -- the extreme phases of `T.obj₂` lie between the smallest and largest extreme phases of
  -- `T.obj₁` and `T.obj₃`, which lie in `I`
  have hmin : min (s.phiMinus T.obj₁) (s.phiMinus T.obj₃) ∈ I := by
    rcases min_choice (s.phiMinus T.obj₁) (s.phiMinus T.obj₃) with h | h <;> rw [h]
    exacts [s.phiMinus_mem_of_interval h₁ hA, s.phiMinus_mem_of_interval h₃ hB]
  have hmax : max (s.phiPlus T.obj₁) (s.phiPlus T.obj₃) ∈ I := by
    rcases max_choice (s.phiPlus T.obj₁) (s.phiPlus T.obj₃) with h | h <;> rw [h]
    exacts [s.phiPlus_mem_of_interval h₁ hA, s.phiPlus_mem_of_interval h₃ hB]
  have hle := s.phiMinus_le_phiPlus T.obj₂
  have h₁' := s.min_le_phiMinus T hT hE
  have h₂' := s.phiPlus_le_max T hT hE
  rw [s.interval_iff_phiMinus_mem_and_phiPlus_mem hE]
  exact ⟨Set.OrdConnected.out ‹_› hmin hmax ⟨h₁', hle.trans h₂'⟩,
    Set.OrdConnected.out ‹_› hmin hmax ⟨h₁'.trans hle, h₂'⟩⟩

/-- A property of objects that contains the zero objects, is closed under isomorphisms and under
extensions in distinguished triangles, and contains every slice `P(φ)` with `φ ∈ I`, contains the
interval subcategory `P(I)`. -/
theorem interval_le_of_isTriangulatedClosed₂ (Q : ObjectProperty C) [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] (h : ∀ φ ∈ I, s.P φ ≤ Q) :
    s.interval I ≤ Q :=
  fun _ ⟨F, hF⟩ ↦ F.prop_of_forall_factor Q fun j ↦ h _ (hF j) _ (F.mem_factor j)

/-- For a nonempty order-connected set `I`, the interval subcategory `P(I)` is the smallest
isomorphism-closed property of objects that is closed under extensions in distinguished triangles
and contains every slice `P(φ)` with `φ ∈ I` (Bridgeland, the paragraph before Lemma 3.4). -/
theorem isLeast_interval (hI : I.Nonempty) [I.OrdConnected] :
    IsLeast {Q : ObjectProperty C | Q.IsClosedUnderIsomorphisms ∧ Q.IsTriangulatedClosed₂ ∧
      ∀ φ ∈ I, s.P φ ≤ Q} (s.interval I) := by
  refine ⟨⟨inferInstance, inferInstance, fun φ hφ ↦ s.P_le_interval hφ⟩,
    fun Q ⟨_, _, hQ⟩ ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hI
  have : Q.ContainsZero :=
    ⟨⟨0, isZero_zero C, hQ φ hφ _ ((s.P φ).prop_of_isZero (isZero_zero C))⟩⟩
  exact s.interval_le_of_isTriangulatedClosed₂ Q hQ

/-- There are no nonzero maps from an object of `P(I)` to an object of `P(J)` when every phase
in `I` is larger than every phase in `J`. -/
theorem hom_eq_zero_of_interval (hIJ : ∀ x ∈ I, ∀ y ∈ J, y < x) {X Y : C}
    (hX : s.interval I X) (hY : s.interval J Y) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨F, hF⟩ := hX
  -- every factor of `F` is left orthogonal to `P(J)`, hence so is `X`
  have : (s.interval J).leftOrthogonal X := F.prop_of_forall_factor _ fun i _ g ⟨G, hG⟩ ↦
    s.rightOrthogonal_of_phase_lt G (fun j ↦ hIJ _ (hF i) _ (hG j)) g (F.mem_factor i)
  exact this f hY

/-- **Bridgeland, Lemma 3.4**, for the largest phase. Let `A → E → B → A⟦1⟧` be a distinguished
triangle with `A` and `E` nonzero and `E`, `B` in `P(I)` for a set `I` of length at most one.
Then `φ⁺(A) ≤ φ⁺(E)`. -/
theorem phiPlus_le_phiPlus_of_distTriang (hI : ∀ x ∈ I, ∀ y ∈ I, y ≤ x + 1) (T : Triangle C)
    (hT : T ∈ distTriang C) (hA : ¬ IsZero T.obj₁) (hE : ¬ IsZero T.obj₂)
    (h₂ : s.interval I T.obj₂) (h₃ : s.interval I T.obj₃) :
    s.phiPlus T.obj₁ ≤ s.phiPlus T.obj₂ := by
  by_contra! h
  -- an object of `P(φ⁺(A))` maps nonzero to `A`; in the triangle `B⟦-1⟧ → A → E → B` it maps
  -- to zero in `E` and in `B⟦-1⟧`, by the phase bounds, so to zero in `A`
  obtain ⟨A', f, hA', hf⟩ := (s.isGreatest_phiPlus hA).1
  refine hf ((s.P (s.phiPlus T.obj₁)).rightOrthogonal.ext_of_isTriangulatedClosed₂ _
    (inv_rot_of_distTriang _ hT) (fun _ g hX ↦ ?_)
    (fun _ g hX ↦ s.hom_eq_zero_of_phiPlus_lt hX h g) f hA')
  by_cases hB : IsZero T.obj₃
  · exact ((shiftFunctor C (-1 : ℤ)).map_isZero hB).eq_of_tgt _ _
  refine s.hom_eq_zero_of_phiPlus_lt hX ?_ g
  have := hI _ (s.phiMinus_mem_of_interval h₂ hE) _ (s.phiPlus_mem_of_interval h₃ hB)
  have := s.phiMinus_le_phiPlus T.obj₂
  rw [Triangle.invRotate_obj₁, s.phiPlus_shift hB]
  push_cast
  linarith

/-- **Bridgeland, Lemma 3.4**, for the smallest phase. Let `A → E → B → A⟦1⟧` be a
distinguished triangle with `E` and `B` nonzero and `A`, `E` in `P(I)` for a set `I` of length at
most one. Then `φ⁻(E) ≤ φ⁻(B)`. -/
theorem phiMinus_le_phiMinus_of_distTriang (hI : ∀ x ∈ I, ∀ y ∈ I, y ≤ x + 1) (T : Triangle C)
    (hT : T ∈ distTriang C) (hE : ¬ IsZero T.obj₂) (hB : ¬ IsZero T.obj₃)
    (h₁ : s.interval I T.obj₁) (h₂ : s.interval I T.obj₂) :
    s.phiMinus T.obj₂ ≤ s.phiMinus T.obj₃ := by
  by_contra! h
  -- `B` maps nonzero to an object of `P(φ⁻(B))`; in the triangle `E → B → A⟦1⟧ → E⟦1⟧` the
  -- objects `E` and `A⟦1⟧` map to zero there, by the phase bounds, so `B` does too
  obtain ⟨B', f, hB', hf⟩ := (s.isLeast_phiMinus hB).1
  refine hf ((s.P (s.phiMinus T.obj₃)).leftOrthogonal.ext_of_isTriangulatedClosed₂ _
    (rot_of_distTriang _ hT) (fun _ g hY ↦ s.hom_eq_zero_of_lt_phiMinus hY h g)
    (fun _ g hY ↦ ?_) f hB')
  by_cases hA : IsZero T.obj₁
  · exact ((shiftFunctor C (1 : ℤ)).map_isZero hA).eq_of_src _ _
  refine s.hom_eq_zero_of_lt_phiMinus hY ?_ g
  have := hI _ (s.phiMinus_mem_of_interval h₁ hA) _ (s.phiPlus_mem_of_interval h₂ hE)
  have := s.phiMinus_le_phiPlus T.obj₂
  rw [Triangle.rotate_obj₃, s.phiMinus_shift hA]
  push_cast
  linarith

/-- In a triangulated category, for an upper set `I` of phases, every object `E` is an extension
of an object of `P(Iᶜ)` by an object of `P(I)`: it sits in a distinguished triangle
`E' → E → E'' → E'⟦1⟧` with `E' ∈ P(I)` and `E'' ∈ P(Iᶜ)`. -/
theorem extensionProduct_interval_compl [IsTriangulated C] (hI : IsUpperSet I) :
    (s.interval I).extensionProduct (s.interval Iᶜ) = ⊤ := by
  have := hI.ordConnected
  have := hI.compl.ordConnected
  refine top_le_iff.1 fun E _ ↦ ?_
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  suffices ∀ i, (s.interval I).extensionProduct (s.interval Iᶜ) (F.obj i) from
    ObjectProperty.prop_of_iso _ F.isoTop (this (Fin.last F.n))
  -- induction on the steps `Eᵢ`: once a factor has a phase in `Iᶜ`, so do all later ones, since
  -- the phases decrease and `I` is an upper set
  intro i
  induction i using Fin.induction with
  | zero =>
    exact ObjectProperty.le_extensionProduct_left _ _
      ((s.interval I).prop_of_isZero F.isZero_obj_zero)
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    by_cases hi : F.phase i ∈ I
    · -- all factors up to `Aᵢ` have phase in `I`, so `Eᵢ₊₁ ∈ P(I)`
      refine ObjectProperty.le_extensionProduct_left _ _
        (F.prop_obj_of_forall_factor _ _ fun j hj ↦ s.P_le_interval ?_ _ (F.mem_factor j))
      exact hI (F.phase_strictAnti.antitone (Fin.castSucc_lt_succ_iff.1 hj)) hi
    · -- `Eᵢ₊₁` is an extension of `Aᵢ ∈ P(Iᶜ)` by `Eᵢ ∈ P(I) * P(Iᶜ)`, and
      -- `P(Iᶜ) * P(Iᶜ) ≤ P(Iᶜ)`
      have hE : (((s.interval I).extensionProduct (s.interval Iᶜ)).extensionProduct
          (s.interval Iᶜ)) (F.obj i.succ) :=
        ⟨_, _, _, _, _, hT, ih, s.P_le_interval hi _ (F.mem_factor i)⟩
      rw [ObjectProperty.extensionProduct_assoc] at hE
      exact ObjectProperty.monotone_extensionProduct_right _
        (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) _ hE

/-- The truncation of an object at a phase `a`: in a triangulated category, every object `E`
sits in a distinguished triangle `E' → E → E'' → E'⟦1⟧` with `E' ∈ P((a, ∞))` and
`E'' ∈ P((-∞, a])`. There are no nonzero maps from `P((a, ∞))` to `P((-∞, a])`
(`TauCeti.Slicing.hom_eq_zero_of_interval`). -/
theorem extensionProduct_interval_Ioi_Iic [IsTriangulated C] (a : ℝ) :
    (s.interval (Set.Ioi a)).extensionProduct (s.interval (Set.Iic a)) = ⊤ := by
  simpa using s.extensionProduct_interval_compl (IsUpperSet.Ioi a)

end Slicing

end TauCeti
