/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Shift
public import TauCeti.CategoryTheory.Triangulated.Slicing.Uniqueness

/-!
# Interval subcategories of a slicing

For a slicing `s`, the subcategory `s.interval I` consists of objects whose Harder–Narasimhan
phases lie in `I`. For an interval it suffices to test the two extreme phases of a nonzero
object. This gives extension closure, and for intervals of length at most one it also
bounds the phases of the outer vertices of a distinguished triangle (Bridgeland's Lemma 3.4).

Cutting the phases at `a` gives a distinguished triangle with terms of phases above `a`
and at most `a`, respectively. This is the decomposition needed for the t-structure at `a`.
Only this decomposition uses the octahedral axiom, through associativity of the extension
product.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, §3, the paragraph
  before Lemma 3.4 and Lemma 3.4.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated ZeroObject ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (s : Slicing C) {I J : Set ℝ} {E : C}

/-- The objects admitting a Harder–Narasimhan filtration with all phases in `I`. -/
def interval (I : Set ℝ) : ObjectProperty C :=
  fun E ↦ ∃ F : HNFiltration s.P E, ∀ i, F.phase i ∈ I

lemma interval_iff : s.interval I E ↔ ∃ F : HNFiltration s.P E, ∀ i, F.phase i ∈ I :=
  Iff.rfl

instance (I : Set ℝ) : (s.interval I).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨F, hF⟩ := s.interval_iff.mp h
    exact s.interval_iff.mpr ⟨F.ofIso e, hF⟩

instance (I : Set ℝ) : (s.interval I).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, s.interval_iff.mpr
    ⟨HNFiltration.ofIsZero (isZero_zero C), fun i ↦ i.elim0⟩⟩

/-- Membership can be checked on any one filtration, even for disconnected phase sets. -/
theorem interval_iff_forall_phase_mem (F : HNFiltration s.P E) :
    s.interval I E ↔ ∀ i, F.phase i ∈ I := by
  refine ⟨fun h i ↦ ?_, fun h ↦ s.interval_iff.mpr ⟨F, h⟩⟩
  obtain ⟨G, hG⟩ := s.interval_iff.mp h
  let j := i.cast (s.n_eq_n F G (Iso.refl E))
  rw [s.phase_eq_phase F G (Iso.refl E) (j := j) rfl]
  exact hG j

theorem interval_mono : Monotone s.interval := by
  intro I J h E hE
  obtain ⟨F, hF⟩ := s.interval_iff.mp hE
  exact s.interval_iff.mpr ⟨F, fun i ↦ h (hF i)⟩

@[simp]
theorem interval_empty : s.interval ∅ = IsZero (C := C) := by
  ext E
  refine ⟨fun h ↦ ?_, fun h ↦ (s.interval ∅).prop_of_isZero h⟩
  obtain ⟨F, hF⟩ := s.interval_iff.mp h
  exact F.isZero_of_n_eq_zero (Nat.eq_zero_of_not_pos fun hn ↦ hF ⟨0, hn⟩)

@[simp]
theorem interval_univ : s.interval univ = ⊤ := by
  ext E
  simp [s.interval_iff_forall_phase_mem (s.hnFiltration E)]

@[simp]
theorem interval_inter (I J : Set ℝ) : s.interval (I ∩ J) = s.interval I ⊓ s.interval J := by
  ext E
  simp [s.interval_iff_forall_phase_mem (s.hnFiltration E), forall_and]

/-- The two extreme phases of a nonzero object in `P(I)` lie in `I`. -/
theorem phiMinus_mem_and_phiPlus_mem (hE : ¬ IsZero E) (h : s.interval I E) :
    s.phiMinus E ∈ I ∧ s.phiPlus E ∈ I := by
  obtain ⟨F, hF⟩ := s.interval_iff.mp h
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiMinus_eq_phase F, s.phiPlus_eq_phase F]
  exact ⟨hF _, hF _⟩

/-- For an interval, the two extreme phases suffice to test membership. -/
theorem interval_iff_of_ordConnected [hI : OrdConnected I] (hE : ¬ IsZero E) :
    s.interval I E ↔ s.phiMinus E ∈ I ∧ s.phiPlus E ∈ I :=
  ⟨s.phiMinus_mem_and_phiPlus_mem hE, fun h ↦ s.interval_iff.mpr
    ⟨s.hnFiltration E, fun i ↦ hI.out h.1 h.2 (s.phase_mem_Icc _ i)⟩⟩

/-- A nonzero object lies in `P([a, b])` exactly when `a ≤ φ⁻(E)` and `φ⁺(E) ≤ b`. -/
theorem interval_Icc_iff (hE : ¬ IsZero E) {a b : ℝ} :
    s.interval (Icc a b) E ↔ a ≤ s.phiMinus E ∧ s.phiPlus E ≤ b := by
  have h := s.phiMinus_le_phiPlus E
  rw [s.interval_iff_of_ordConnected hE, mem_Icc, mem_Icc]
  exact ⟨fun h' ↦ ⟨h'.1.1, h'.2.2⟩, fun h' ↦ ⟨⟨h'.1, h.trans h'.2⟩, h'.1.trans h, h'.2⟩⟩

/-- Every object lies in `P([φ⁻(E), φ⁺(E)])`, a zero object included. -/
theorem interval_Icc_phiMinus_phiPlus (E : C) : s.interval (Icc (s.phiMinus E) (s.phiPlus E)) E :=
  s.interval_iff.mpr ⟨s.hnFiltration E, s.phase_mem_Icc _⟩

@[simp]
theorem interval_singleton (φ : ℝ) : s.interval {φ} = s.P φ := by
  ext E
  by_cases hE : IsZero E
  · exact iff_of_true ((s.interval _).prop_of_isZero hE) ((s.P _).prop_of_isZero hE)
  rw [s.interval_iff_of_ordConnected hE, s.P_iff_phiMinus_eq_and_phiPlus_eq hE]
  simp

theorem P_le_interval {φ : ℝ} (h : φ ∈ I) : s.P φ ≤ s.interval I :=
  (s.interval_singleton φ) ▸ s.interval_mono (singleton_subset_iff.mpr h)

/-- Shifting a slicing by `c` translates its interval subcategories by `c`,
written in the normal form of `Set.image_add_right`. -/
@[simp]
theorem interval_shift (c : ℝ) (I : Set ℝ) :
    (s.shift c).interval I = s.interval ((· + -c) ⁻¹' I) := by
  ext E
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have hf : StrictMonoOn (· - c) (Set.range F.phase) := fun _ _ _ _ h ↦ sub_lt_sub_right h c
  have hQ : ∀ i, (s.shift c).P (F.phase i - c) (F.factor i) := fun i ↦ by simpa using F.mem_factor i
  rw [(s.shift c).interval_iff_forall_phase_mem (F.mapPhase (· - c) hf hQ),
    s.interval_iff_forall_phase_mem F]
  simp only [HNFiltration.mapPhase_phase, mem_preimage, sub_eq_add_neg]
  exact (finCongr (F.mapPhase_n _ hf hQ)).forall_congr_right (q := fun i ↦ F.phase i + -c ∈ I)

/-- Nested translation preimages on `s.interval` combine by adding their offsets. -/
@[simp]
theorem interval_preimage_add_preimage_add (a b : ℝ) (I : Set ℝ) :
    s.interval ((· + a) ⁻¹' ((· + b) ⁻¹' I)) = s.interval ((· + (a + b)) ⁻¹' I) := by
  simp [preimage_preimage, add_assoc]

/-- Mathlib's shift of an object property is a preimage, so phases translate by `-n`. -/
@[simp]
theorem shift_interval (I : Set ℝ) (n : ℤ) :
    (s.interval I).shift n = s.interval ((· + (n : ℝ)) ⁻¹' I) := by
  ext E
  rw [prop_shift_iff, s.interval_iff_forall_phase_mem (s.hnFiltration (E⟦n⟧)),
    s.interval_iff_forall_phase_mem (s.hnFiltration E)]
  have hn := s.hnFiltration_n_shift (E := E) n
  exact (finCongr hn).forall_congr fun j ↦ by
    rw [s.hnFiltration_phase_shift n (i := j.cast hn) rfl]
    rfl

/-- Test membership of a shifted object by pulling back the phase set along translation. -/
@[simp]
theorem interval_shift_iff (I : Set ℝ) (n : ℤ) (E : C) :
    s.interval I (E⟦n⟧) ↔ s.interval ((· + (n : ℝ)) ⁻¹' I) E := by
  rw [← prop_shift_iff (s.interval I) n E, s.shift_interval]

/-- The subcategory of objects with phases in an interval is closed under extensions. -/
instance [hI : OrdConnected I] : (s.interval I).IsTriangulatedClosed₂ where
  ext₂' T hT h₁ h₃ := by
    apply (s.interval I).le_isoClosure
    by_cases hA : IsZero T.obj₁
    · have := (T.isZero₁_iff_isIso₂ hT).mp hA
      exact (s.interval I).prop_of_iso (asIso T.mor₂).symm h₃
    by_cases hB : IsZero T.obj₃
    · have := (T.isZero₃_iff_isIso₁ hT).mp hB
      exact (s.interval I).prop_of_iso (asIso T.mor₁) h₁
    obtain ⟨a, b⟩ := s.phiMinus_mem_and_phiPlus_mem hA h₁
    obtain ⟨c, d⟩ := s.phiMinus_mem_and_phiPlus_mem hB h₃
    have lo := min_rec' (· ∈ I) a c
    have hi := max_rec' (· ∈ I) b d
    by_cases hE : IsZero T.obj₂
    · exact (s.interval I).prop_of_isZero hE
    refine s.interval_iff.mpr ⟨s.hnFiltration _, fun i ↦ hI.out lo hi ?_⟩
    exact Icc_subset_Icc (s.min_le_phiMinus T hT hE) (s.phiPlus_le_max T hT hE)
      (s.phase_mem_Icc _ i)

instance (φ : ℝ) : (s.P φ).IsTriangulatedClosed₂ := by
  rw [← s.interval_singleton]
  infer_instance

/-- For nonempty `I`, every isomorphism- and extension-closed property contains `P(I)`
exactly when it contains all the slices indexed by `I`. Thus for intervals `P(I)` is
the smallest such property. -/
theorem interval_le_iff (hI : I.Nonempty) {Q : ObjectProperty C}
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] :
    s.interval I ≤ Q ↔ ∀ φ ∈ I, s.P φ ≤ Q := by
  refine ⟨fun h _ hφ ↦ (s.P_le_interval hφ).trans h, fun h E hE ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hI
  have : Q.ContainsZero := ⟨0, isZero_zero C, h φ hφ _ (s.P φ).prop_zero⟩
  obtain ⟨F, hF⟩ := s.interval_iff.mp hE
  exact F.prop_of_forall_factor Q fun i ↦ h _ (hF i) _ (F.mem_factor i)

/-- Bridgeland, Lemma 3.4. In a phase range of length at most one, the first vertex
has greatest phase at most that of the middle vertex, and the last vertex has least
phase at least that of the middle vertex. -/
theorem phiPlus_le_and_le_phiMinus (T : Triangle C) (hT : T ∈ distTriang C)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≤ y + 1)
    (h₁ : s.interval I T.obj₁) (h₂ : s.interval I T.obj₂) (h₃ : s.interval I T.obj₃)
    (hA : ¬ IsZero T.obj₁) (hE : ¬ IsZero T.obj₂) (hB : ¬ IsZero T.obj₃) :
    s.phiPlus T.obj₁ ≤ s.phiPlus T.obj₂ ∧ s.phiMinus T.obj₂ ≤ s.phiMinus T.obj₃ := by
  obtain ⟨hl, hu⟩ := s.phiMinus_mem_and_phiPlus_mem hE h₂
  constructor
  · have h := s.phiPlus_le_max _ (inv_rot_of_distTriang T hT) hA
    simp only [Triangle.invRotate, Triangle.mk_obj₁, s.phiPlus_shift hB, Int.cast_neg,
      Int.cast_one, le_max_iff, ← sub_eq_add_neg, le_sub_iff_add_le] at h
    exact h.elim (fun h₁₃ ↦ le_of_add_le_add_right
      (h₁₃.trans (hI _ (s.phiMinus_mem_and_phiPlus_mem hB h₃).2 _ hu))) id
  · have h := s.min_le_phiMinus _ (rot_of_distTriang T hT) hB
    simp only [Triangle.rotate, Triangle.mk_obj₃, s.phiMinus_shift hA, Int.cast_one,
      min_le_iff] at h
    exact h.elim id fun h₁₃ ↦ (hI _ hl _ (s.phiMinus_mem_and_phiPlus_mem hA h₁).1).trans h₁₃

/-- No nonzero morphism goes from a higher phase range to a strictly lower one. -/
theorem hom_eq_zero_of_interval {A B : C} (h : ∀ x ∈ I, ∀ y ∈ J, y < x)
    (hA : s.interval I A) (hB : s.interval J B) (f : A ⟶ B) : f = 0 := by
  obtain ⟨F, hF⟩ := s.interval_iff.mp hA
  refine F.prop_of_forall_factor (s.interval J).leftOrthogonal ?_ f hB
  intro i Y g hY
  obtain ⟨H, hH⟩ := s.interval_iff.mp hY
  exact s.rightOrthogonal_of_phase_lt H (fun j ↦ h _ (hF i) _ (hH j)) g (F.mem_factor i)

/-- Cutting an interval at `a` gives the extension product of its upper and lower parts,
in that order. In particular, taking the whole line gives a truncation triangle for
every object. -/
theorem interval_eq_extensionProduct [IsTriangulated C] (I : Set ℝ) [OrdConnected I] (a : ℝ) :
    s.interval I = extensionProduct (s.interval (I ∩ Ioi a)) (s.interval (I ∩ Iic a)) := by
  refine le_antisymm ?_ (extensionProduct_le_of_isTriangulatedClosed₂
    (s.interval_mono inter_subset_left) (s.interval_mono inter_subset_left))
  intro E hE
  obtain ⟨F, hF⟩ := s.interval_iff.mp hE
  let U := s.interval (I ∩ Ioi a)
  let L := s.interval (I ∩ Iic a)
  have step (i : Fin (F.n + 1)) : extensionProduct U L (F.obj i) := by
    induction i using Fin.induction with
    | zero => exact le_extensionProduct_left L _ (U.prop_of_isZero F.isZero_obj_zero)
    | succ i ih =>
      rcases lt_or_ge a (F.phase i) with hi | hi
      · -- All factors so far have phase above the cut.
        apply le_extensionProduct_left L
        apply F.prop_obj_of_forall_factor
        intro j hj
        have hji : j ≤ i := Fin.castSucc_lt_succ_iff.mp hj
        exact s.P_le_interval (I := I ∩ Ioi a)
          ⟨hF j, hi.trans_le (F.phase_strictAnti.antitone hji)⟩ _ (F.mem_factor j)
      · -- Append the new low factor to the lower part by the octahedral axiom.
        obtain ⟨g, k, hT⟩ := F.exists_distTriang i
        have hL : L (F.factor i) :=
          s.P_le_interval (I := I ∩ Iic a) ⟨hF i, hi⟩ _ (F.mem_factor i)
        have h : extensionProduct (extensionProduct U L) L (F.obj i.succ) :=
          ⟨_, _, _, _, _, hT, ih, hL⟩
        rw [extensionProduct_assoc] at h
        exact monotone_extensionProduct_right U
          (extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) _ h
  exact (extensionProduct U L).prop_of_iso F.isoTop (step _)

/-- Every object admits a truncation triangle with phases above `a` on the left
and at most `a` on the right. -/
theorem extensionProduct_interval_Ioi_Iic [IsTriangulated C] (a : ℝ) :
    extensionProduct (s.interval (Ioi a)) (s.interval (Iic a)) = ⊤ := by
  simpa only [s.interval_univ, univ_inter] using (s.interval_eq_extensionProduct univ a).symm

end TauCeti.Slicing
