/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Shift
public import TauCeti.CategoryTheory.Triangulated.Slicing.Uniqueness
import TauCeti.Order.Fin.Basic

/-!
# Interval subcategories of a slicing

For a slicing `s`, the subcategory `s.interval I` consists of objects whose Harder–Narasimhan
phases lie in `I`. For an interval it suffices to test the two extreme phases of a nonzero
object. This gives extension closure, and for intervals of length at most one it also
bounds the phases of the outer vertices of a distinguished triangle (Bridgeland's Lemma 3.4).
The slice `s.P φ` is `s.interval {φ}`, so two slicings are equal when each slice of the first of
phase in one interval `(c, c + 1]` lies in the slice of the second of the same phase
(`TauCeti.Slicing.eq_of_P_le`).

Cutting the phases along an upper set gives a distinguished triangle whose first term has
phases in the upper set and whose last term has phases outside it. Cutting at `a`, with
phases above `a` and at most `a`, is the decomposition needed for the t-structure at `a`;
cutting the phases in `(x, z]` at `y` writes `P((x, z])` as the extension product of `P((y, z])`
and `P((x, y])` (`TauCeti.Slicing.interval_Ioc_eq_extensionProduct`).
Only these decompositions use the octahedral axiom.

For two slicings `s` and `t` with bounds on the phases of `s` against those of `t`, a nonzero object
`E` of `s.P φ` whose largest `t`-phase exceeds `a` gives a nonzero object `A` with `t`-phases above
`a` and `s`-phases at most `φ` (`TauCeti.Slicing.exists_interval_Ioc_of_lt_phiPlus`). The proof
takes for `A` the step of the filtration of `E` for `t` made of the factors of phase above `a`; the
statement does not record this. This is the comparison step in Bridgeland's Lemma 6.4 and in Bayer's
Lemma 2.9.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, §3, the paragraph
  before Lemma 3.4 and Lemma 3.4, and the proof of Lemma 6.4.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), the proof of Lemma 2.9.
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

/-- When a nonzero object of the slice `P(φ)` has all its phases in `I`, the phase `φ` lies in
`I`. -/
theorem mem_of_P_of_interval {φ : ℝ} (hE : ¬ IsZero E) (hφ : s.P φ E) (h : s.interval I E) :
    φ ∈ I := by
  rw [← s.phiPlus_eq_of_mem hE hφ]
  exact (s.phiMinus_mem_and_phiPlus_mem hE h).2

/-- Every object lies in `P([φ⁻(E), φ⁺(E)])`, a zero object included. -/
theorem interval_Icc_phiMinus_phiPlus (E : C) : s.interval (Icc (s.phiMinus E) (s.phiPlus E)) E :=
  s.interval_iff.mpr ⟨s.hnFiltration E, s.phase_mem_Icc _⟩

/-- For an interval, the two extreme phases suffice to test membership. -/
theorem interval_iff_of_ordConnected [hI : OrdConnected I] (hE : ¬ IsZero E) :
    s.interval I E ↔ s.phiMinus E ∈ I ∧ s.phiPlus E ∈ I :=
  ⟨s.phiMinus_mem_and_phiPlus_mem hE, fun h ↦
    s.interval_mono (hI.out h.1 h.2) _ (s.interval_Icc_phiMinus_phiPlus E)⟩

/-- A nonzero object lies in `P([a, b])` exactly when `a ≤ φ⁻(E)` and `φ⁺(E) ≤ b`. -/
theorem interval_Icc_iff (hE : ¬ IsZero E) {a b : ℝ} :
    s.interval (Icc a b) E ↔ a ≤ s.phiMinus E ∧ s.phiPlus E ≤ b := by
  have h := s.phiMinus_le_phiPlus E
  rw [s.interval_iff_of_ordConnected hE, mem_Icc, mem_Icc]
  exact ⟨fun h' ↦ ⟨h'.1.1, h'.2.2⟩, fun h' ↦ ⟨⟨h'.1, h.trans h'.2⟩, h'.1.trans h, h'.2⟩⟩

/-- A nonzero object lies in `P((a, b])` exactly when `a < φ⁻(E)` and `φ⁺(E) ≤ b`. -/
theorem interval_Ioc_iff (hE : ¬ IsZero E) {a b : ℝ} :
    s.interval (Ioc a b) E ↔ a < s.phiMinus E ∧ s.phiPlus E ≤ b := by
  have h := s.phiMinus_le_phiPlus E
  rw [s.interval_iff_of_ordConnected hE, mem_Ioc, mem_Ioc]
  exact ⟨fun h' ↦ ⟨h'.1.1, h'.2.2⟩, fun h' ↦ ⟨⟨h'.1, h.trans h'.2⟩, h'.1.trans_le h, h'.2⟩⟩


@[simp]
theorem interval_singleton (φ : ℝ) : s.interval {φ} = s.P φ := by
  ext E
  by_cases hE : IsZero E
  · exact iff_of_true ((s.interval _).prop_of_isZero hE) ((s.P _).prop_of_isZero hE)
  rw [s.interval_iff_of_ordConnected hE, s.P_iff_phiMinus_eq_and_phiPlus_eq hE]
  simp

/-- Two slicings are equal as soon as each slice of the first whose phase lies in one interval
`(c, c + 1]` of length one lies in the slice of the second of the same phase. -/
theorem eq_of_P_le {s t : Slicing C} (c : ℝ) (h : ∀ φ ∈ Ioc c (c + 1), s.P φ ≤ t.P φ) :
    s = t := by
  -- a phase `φ` is moved into `(c, c + 1]` by an integer, shifting the object
  have hst (φ : ℝ) : s.P φ ≤ t.P φ := fun E hE ↦ by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc one_pos φ c
    rw [zsmul_one] at hn
    exact (t.shift_int_iff φ n E).1 (h _ hn _ ((s.shift_int_iff φ n E).2 hE))
  refine Slicing.ext (funext fun φ ↦ (hst φ).antisymm fun E hE ↦ ?_)
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  -- the filtration of `E` for `s` is one for `t`, so all its phases are `φ`
  let G : HNFiltration t.P E := { F with mem_factor := fun i ↦ hst _ _ (F.mem_factor i) }
  rw [← t.interval_singleton, t.interval_iff_forall_phase_mem G] at hE
  rw [← s.interval_singleton]
  exact s.interval_iff.2 ⟨F, hE⟩

theorem P_le_interval {φ : ℝ} (h : φ ∈ I) : s.P φ ≤ s.interval I :=
  (s.interval_singleton φ) ▸ s.interval_mono (singleton_subset_iff.mpr h)

/-- For `φ ∈ I`, if every slice `s.P ψ` with `ψ ∈ I` and `ψ ≠ φ` consists of zero objects, the
objects with phases in `I` form the slice `s.P φ`. -/
theorem interval_eq_P_of_forall {φ : ℝ} (hφ : φ ∈ I)
    (h : ∀ ψ ∈ I, ∀ X, s.P ψ X → ¬ IsZero X → ψ = φ) : s.interval I = s.P φ := by
  refine le_antisymm (fun X hX ↦ ?_) (s.P_le_interval hφ)
  obtain ⟨F, hF⟩ := s.interval_iff.1 hX
  rw [← s.interval_singleton]
  exact s.interval_iff.2 ⟨F, fun i ↦
    mem_singleton_iff.2 (h _ (hF i) _ (F.mem_factor i) (F.not_isZero_factor i))⟩

/-- The objects with phases in `I` for `f • s` are those with phases in `f ⁻¹' I` for `s`. -/
@[simp]
theorem interval_smul (f : CircleDeg1Liftˣ) (I : Set ℝ) :
    (f • s).interval I = s.interval (f ⁻¹' I) := by
  ext E
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have hf : StrictMonoOn f (range F.phase) :=
    (CircleDeg1Lift.toOrderIso f).strictMono.strictMonoOn _
  have hQ : ∀ i, (f • s).P (f (F.phase i)) (F.factor i) := fun i ↦ by
    simpa only [P_smul_apply_apply] using F.mem_factor i
  rw [(f • s).interval_iff_forall_phase_mem (F.mapPhase f hf hQ),
    s.interval_iff_forall_phase_mem F]
  simpa only [HNFiltration.mapPhase_phase, mem_preimage, finCongr_apply] using
    (finCongr (F.mapPhase_n _ hf hQ)).forall_congr_right (q := fun i ↦ f (F.phase i) ∈ I)

/-- Shifting a slicing by `c` translates its interval subcategories by `c`,
written in the normal form of `Set.image_add_right`. -/
@[simp]
theorem interval_shift (c : ℝ) (I : Set ℝ) :
    (s.shift c).interval I = s.interval ((· + -c) ⁻¹' I) := by
  rw [← neg_neg c, ← translate_smul, interval_smul, neg_neg]
  exact congrArg s.interval (Set.ext fun x ↦ by
    rw [mem_preimage, mem_preimage, CircleDeg1Lift.translate_apply, add_comm])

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
    exact s.interval_mono ((Icc_subset_Icc (s.min_le_phiMinus T hT hE)
      (s.phiPlus_le_max T hT hE)).trans (hI.out lo hi)) _ (s.interval_Icc_phiMinus_phiPlus _)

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

/-- Bridgeland, Lemma 3.4, for the greatest phase. In a phase range of length at most one,
the first vertex of a distinguished triangle has greatest phase at most that of the middle vertex.
Only the middle and last vertices need to lie in the range. -/
theorem phiPlus_le_phiPlus_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≤ y + 1) (h₂ : s.interval I T.obj₂) (h₃ : s.interval I T.obj₃)
    (hA : ¬ IsZero T.obj₁) (hE : ¬ IsZero T.obj₂) :
    s.phiPlus T.obj₁ ≤ s.phiPlus T.obj₂ := by
  by_contra! h
  -- An object of `P(φ⁺(A))` maps nonzero to `A`, but maps to zero in `E` and in `B⟦-1⟧`.
  obtain ⟨A', f, hA', hf⟩ := (s.isGreatest_phiPlus hA).1
  refine hf ((s.P (s.phiPlus T.obj₁)).rightOrthogonal.ext_of_isTriangulatedClosed₂ _
    (inv_rot_of_distTriang _ hT) (fun _ g hX ↦ ?_)
    (fun _ g hX ↦ s.hom_eq_zero_of_phiPlus_lt hX h g) f hA')
  by_cases hB : IsZero T.obj₃
  · exact ((shiftFunctor C (-1 : ℤ)).map_isZero hB).eq_of_tgt _ _
  refine s.hom_eq_zero_of_phiPlus_lt hX ?_ g
  have := hI _ (s.phiMinus_mem_and_phiPlus_mem hB h₃).2 _ (s.phiMinus_mem_and_phiPlus_mem hE h₂).1
  have := s.phiMinus_le_phiPlus T.obj₂
  rw [Triangle.invRotate_obj₁, s.phiPlus_shift hB]
  push_cast
  linarith

/-- Bridgeland, Lemma 3.4, for the least phase. In a phase range of length at most one, the
last vertex of a distinguished triangle has least phase at least that of the middle vertex.
Only the first and middle vertices need to lie in the range. -/
theorem phiMinus_le_phiMinus_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≤ y + 1) (h₁ : s.interval I T.obj₁) (h₂ : s.interval I T.obj₂)
    (hE : ¬ IsZero T.obj₂) (hB : ¬ IsZero T.obj₃) :
    s.phiMinus T.obj₂ ≤ s.phiMinus T.obj₃ := by
  by_contra! h
  -- `B` maps nonzero to an object of `P(φ⁻(B))`, but `E` and `A⟦1⟧` map to zero there.
  obtain ⟨B', f, hB', hf⟩ := (s.isLeast_phiMinus hB).1
  refine hf ((s.P (s.phiMinus T.obj₃)).leftOrthogonal.ext_of_isTriangulatedClosed₂ _
    (rot_of_distTriang _ hT) (fun _ g hY ↦ s.hom_eq_zero_of_lt_phiMinus hY h g)
    (fun _ g hY ↦ ?_) f hB')
  by_cases hA : IsZero T.obj₁
  · exact ((shiftFunctor C (1 : ℤ)).map_isZero hA).eq_of_src _ _
  refine s.hom_eq_zero_of_lt_phiMinus hY ?_ g
  have := hI _ (s.phiMinus_mem_and_phiPlus_mem hE h₂).2 _ (s.phiMinus_mem_and_phiPlus_mem hA h₁).1
  have := s.phiMinus_le_phiPlus T.obj₂
  rw [Triangle.rotate_obj₃, s.phiMinus_shift hA]
  push_cast
  linarith

/-- In a distinguished triangle `A ⟶ E ⟶ B ⟶ A⟦1⟧` with the phases of `A` at least `φ - 1` and
those of `E` at least `φ`, the phases of `B` are at least `φ`; so if they are also at most `φ`,
then `B` lies in `P(φ)`. Thus a quotient, in the heart `P((φ - 1, φ])`, of an object of `P(φ)`
lies in `P(φ)` (Bridgeland, proof of Lemma 5.2). -/
theorem P_obj₃_of_distTriang {φ : ℝ} (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : s.interval (Ici (φ - 1)) T.obj₁) (h₂ : s.interval (Ici φ) T.obj₂)
    (h₃ : s.interval (Iic φ) T.obj₃) : s.P φ T.obj₃ := by
  rw [← s.interval_singleton, ← Icc_self, ← Ici_inter_Iic, interval_inter]
  refine ⟨(s.interval (Ici φ)).ext_of_isTriangulatedClosed₂ _ (rot_of_distTriang _ hT) h₂ ?_, h₃⟩
  rw [Triangle.rotate_obj₃, interval_shift_iff]
  exact s.interval_mono (fun x hx ↦ by simpa [sub_le_iff_le_add] using hx) _ h₁

/-- No nonzero morphism goes from a higher phase range to a strictly lower one. -/
theorem hom_eq_zero_of_interval {A B : C} (h : ∀ x ∈ I, ∀ y ∈ J, y < x)
    (hA : s.interval I A) (hB : s.interval J B) (f : A ⟶ B) : f = 0 := by
  obtain ⟨F, hF⟩ := s.interval_iff.mp hA
  refine F.prop_of_forall_factor (s.interval J).leftOrthogonal ?_ f hB
  intro i Y g hY
  obtain ⟨H, hH⟩ := s.interval_iff.mp hY
  exact s.rightOrthogonal_of_phase_lt H (fun j ↦ h _ (hF i) _ (hH j)) g (F.mem_factor i)

/-- Let `E` be a nonzero object of the slice `s.P φ`, and suppose that its largest phase `φ⁺_t(E)`
for a second slicing `t` exceeds `a`. If the slices `s.P χ` with `φ < χ ≤ b` have `t`-phases above
`a - 1`, and the objects with `t`-phases in `(a, φ⁺_t(E)]` have `s`-phases at most `b`, then some
nonzero object `A` has all its `t`-phases in `(a, φ⁺_t(E)]` and all its `s`-phases at most `φ`. The
proof takes for `A` the step of the filtration of `E` for `t` made of the factors of phase above
`a`, but the statement does not record this, nor any map from `A` to `E`. -/
theorem exists_interval_Ioc_of_lt_phiPlus (t : Slicing C) {φ a b : ℝ} (hE : s.P φ E)
    (hE₀ : ¬ IsZero E) (ha : a < t.phiPlus E)
    (hs : ∀ χ ∈ Ioc φ b, s.P χ ≤ t.interval (Ioi (a - 1)))
    (ht : t.interval (Ioc a (t.phiPlus E)) ≤ s.interval (Iic b)) :
    ∃ A, ¬ IsZero A ∧ t.interval (Ioc a (t.phiPlus E)) A ∧ s.interval (Iic φ) A := by
  let F := t.hnFiltration E
  have := NeZero.of_pos (F.n_pos hE₀)
  -- the step `A = Eₖ` collects the factors of `t`-phase greater than `a`
  obtain ⟨k, hk⟩ := F.exists_castSucc_lt_iff_lt_phase a
  have hk₀ : 0 < (k : ℕ) := Fin.lt_def.1 ((hk 0).2 (by rwa [← t.phiPlus_eq_phase F]))
  have hA : t.interval (Ioc a (t.phiPlus E)) (F.obj k) :=
    -- the factor `i` of `F.truncate k` is the factor `Fin.castLE _ i` of `F`, of index `i < k`
    (t.interval_iff_forall_phase_mem (F.truncate k)).2 fun i ↦
      ⟨(hk _).1 (Fin.lt_def.2 i.isLt), (t.phase_mem_Icc F _).2⟩
  have hA₀ : ¬ IsZero (F.obj k) := t.not_isZero_of_n_pos (F.truncate k) (by simpa using hk₀)
  refine ⟨F.obj k, hA₀, hA, (s.interval_iff_of_ordConnected hA₀).2 ?_⟩
  suffices h : s.phiPlus (F.obj k) ≤ φ from ⟨(s.phiMinus_le_phiPlus _).trans h, h⟩
  by_contra! hχ
  -- a nonzero map `f : B ⟶ A` from `B ∈ s.P χ`, `χ > φ`, vanishes in `E ∈ s.P φ`, but
  -- postcomposition with `A ⟶ E` is injective on maps out of `B`, whose `t`-phases exceed those
  -- of the later factors shifted by `-1`
  obtain ⟨B, f, hB, hf⟩ := (s.isGreatest_phiPlus hA₀).1
  have hBt := hs _ ⟨hχ, (s.phiMinus_mem_and_phiPlus_mem hA₀ (ht _ hA)).2⟩ B hB
  refine hf (t.comp_ι_injective_of_leftOrthogonal F k (fun l hl X g hX ↦ ?_) ?_)
  · refine t.hom_eq_zero_of_interval (fun x hx y hy ↦ ?_) hBt (by rwa [t.interval_singleton]) g
    rw [mem_singleton_iff] at hy
    linarith [not_lt.1 (mt (hk l).2 (not_lt.2 hl)), mem_Ioi.1 hx]
  · simpa using s.hom_eq_zero hχ hB hE (f ≫ F.ι k)

/-- Cutting a set `I` of phases, not necessarily an interval, along an upper set `U` gives the
extension product of its parts inside and outside `U`, in that order. In particular, taking the
whole line gives a truncation triangle for every object. -/
theorem interval_eq_extensionProduct [IsTriangulated C] (I : Set ℝ)
    {U : Set ℝ} (hU : IsUpperSet U) :
    s.interval I = extensionProduct (s.interval (I ∩ U)) (s.interval (I ∩ Uᶜ)) := by
  have := hU.compl.ordConnected
  -- Filtrations of `X` and `B` with phases in `U` and in `Uᶜ` concatenate.
  have key {X E B : C} {f : X ⟶ E} {g : E ⟶ B} {δ : B ⟶ X⟦(1 : ℤ)⟧}
      (hT : Triangle.mk f g δ ∈ distTriang C) (F : HNFiltration s.P X) (G : HNFiltration s.P B)
      (hF : ∀ i, F.phase i ∈ U) (hG : ∀ i, G.phase i ∈ Uᶜ) :
      s.interval I E ↔ (∀ i, F.phase i ∈ I) ∧ ∀ i, G.phase i ∈ I := by
    obtain ⟨H, hH⟩ := F.exists_of_distTriang G hT fun i j ↦
      lt_of_not_ge fun h ↦ hG j (hU h (hF i))
    simp only [s.interval_iff_forall_phase_mem H, ← range_subset_iff, hH, union_subset_iff]
  ext E
  constructor
  · intro hE
    obtain ⟨F, -⟩ := s.interval_iff.mp hE
    -- Cut the filtration after its factors with phase in `U`.
    obtain ⟨k, hk⟩ := Fin.exists_forall_iff_val_lt (Q := (F.phase · ∈ U)) fun _ _ hij hj ↦
      hU (F.phase_strictAnti.antitone hij) hj
    obtain ⟨_, B, f, g, δ, hT, ⟨⟩, hB⟩ := F.extensionProduct_singleton_obj k (s.interval Uᶜ)
      fun i hi ↦ s.P_le_interval (mt (hk i).1 (Fin.lt_def.not.1 hi.not_gt)) _ (F.mem_factor i)
    obtain ⟨G, hG⟩ := s.interval_iff.mp hB
    have hFk : ∀ i, (F.truncate k).phase i ∈ U := by
      rw [← range_subset_iff, F.range_truncate_phase]
      rintro _ ⟨i, hi, rfl⟩
      exact (hk i).2 (Fin.lt_def.1 hi)
    have h := (key hT (F.truncate k) G hFk hG).1 hE
    exact ⟨_, B, f, g, δ, hT, s.interval_iff.2 ⟨_, fun i ↦ ⟨h.1 i, hFk i⟩⟩,
      s.interval_iff.2 ⟨G, fun i ↦ ⟨h.2 i, hG i⟩⟩⟩
  · rintro ⟨X, B, f, g, δ, hT, hX, hB⟩
    obtain ⟨F, hF⟩ := s.interval_iff.mp hX
    obtain ⟨G, hG⟩ := s.interval_iff.mp hB
    exact (key hT F G (fun i ↦ (hF i).2) fun i ↦ (hG i).2).2 ⟨fun i ↦ (hF i).1, fun i ↦ (hG i).1⟩

/-- For an upper set `U` of phases, every object admits a truncation triangle with phases in
`U` on the left and in its complement on the right. -/
theorem extensionProduct_interval_compl [IsTriangulated C] {U : Set ℝ} (hU : IsUpperSet U) :
    extensionProduct (s.interval U) (s.interval Uᶜ) = ⊤ := by
  simpa only [s.interval_univ, univ_inter] using
    (s.interval_eq_extensionProduct univ hU).symm

/-- Every object admits a truncation triangle with phases above `a` on the left
and at most `a` on the right. -/
theorem extensionProduct_interval_Ioi_Iic [IsTriangulated C] (a : ℝ) :
    extensionProduct (s.interval (Ioi a)) (s.interval (Iic a)) = ⊤ := by
  simpa only [compl_Ioi] using s.extensionProduct_interval_compl (IsUpperSet.Ioi a)

/-- Cutting the phases in `(x, z]` at `y`, for `x ≤ y ≤ z`: an object has phases in `(x, z]`
exactly when it is an extension of an object with phases in `(x, y]` by an object with phases in
`(y, z]`, that is, it sits in a distinguished triangle `A ⟶ E ⟶ B ⟶ A⟦1⟧` with `A` in
`P((y, z])` and `B` in `P((x, y])`. -/
theorem interval_Ioc_eq_extensionProduct [IsTriangulated C] {x y z : ℝ} (hxy : x ≤ y)
    (hyz : y ≤ z) :
    s.interval (Ioc x z) = extensionProduct (s.interval (Ioc y z)) (s.interval (Ioc x y)) := by
  rw [s.interval_eq_extensionProduct _ (IsUpperSet.Ioi y), compl_Ioi, Ioc_inter_Ioi,
    Ioc_inter_Iic, max_eq_right hxy, min_eq_right hyz]

end TauCeti.Slicing
