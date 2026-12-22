/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Filtration
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The extreme phases of an object of a slicing

Let `s` be a slicing of a pretriangulated category `C`. Every object `E` has a
Harder–Narasimhan filtration `E₀ → E₁ → ⋯ → Eₙ ≅ E`, with `E₀` a zero object and factors
`A₀, …, Aₙ₋₁`, where `Aᵢ ∈ P(φᵢ)` and `φ₀ > ⋯ > φₙ₋₁`. For nonzero `E` the first and last phases
`φ₀` and `φₙ₋₁` do not depend on the filtration (Bridgeland, the paragraph after Definition 3.3):
`φ₀` is the largest phase `φ` with a nonzero map from an object of `P φ` to `E`, and `φₙ₋₁` is the
smallest phase `φ` with a nonzero map from `E` to an object of `P φ`. They are the extreme phases
`φ⁺(E)` and `φ⁻(E)`. In a filtration with a factor, `φ₀` and `φₙ₋₁` sit at the indices `0` and
`⊤` of `Fin n`.

## Main definitions

* `TauCeti.Slicing.phiPlus s E`, `TauCeti.Slicing.phiMinus s E`: the supremum of the phases of
  objects of a slice with a nonzero map to `E`, and the infimum of those with a nonzero map from
  `E` (`TauCeti.Slicing.phiPlus_def`, `TauCeti.Slicing.phiMinus_def`). They are the first and
  last phases of any Harder–Narasimhan filtration of `E` with a factor, and `0` when `E` is zero.

## Main results

* `TauCeti.Slicing.phiPlus_eq_phase`, `TauCeti.Slicing.phiMinus_eq_phase`: the extreme phases
  can be read off any filtration with at least one factor.
* `TauCeti.Slicing.isLeast_phase_obj_succ`, `TauCeti.Slicing.phiMinus_obj_succ`: the phase `φᵢ`
  of a filtration is `φ⁻(Eᵢ₊₁)`, the smallest phase of an object of a slice with a nonzero map from
  the step `Eᵢ₊₁`.
* `TauCeti.Slicing.isGreatest_phiPlus`, `TauCeti.Slicing.isLeast_phiMinus`: for nonzero `E`,
  `φ⁺(E)` is the largest phase of an object of a slice with a nonzero map to `E`, and `φ⁻(E)` the
  smallest phase of an object of a slice with a nonzero map from `E`.
* `TauCeti.Slicing.le_phiPlus_of_hom_ne_zero`, `TauCeti.Slicing.phiMinus_le_of_hom_ne_zero`:
  a nonzero map to `E` from `P φ` has `φ ≤ φ⁺(E)`, and one from `E` to `P φ` has `φ⁻(E) ≤ φ`;
  equivalently `TauCeti.Slicing.hom_eq_zero_of_phiPlus_lt` and
  `TauCeti.Slicing.hom_eq_zero_of_lt_phiMinus`.
* `TauCeti.Slicing.phiMinus_le_phiPlus`: `φ⁻(E) ≤ φ⁺(E)`.
* `TauCeti.Slicing.phiMinus_eq_phiPlus_iff`: `φ⁻(E) = φ⁺(E)` exactly when `E` lies in some slice
  `P φ`. For nonzero `E`, `TauCeti.Slicing.P_iff_phiMinus_eq_and_phiPlus_eq` says that `E ∈ P φ`
  exactly when both extreme phases are `φ`.
* `TauCeti.Slicing.phiPlus_injective`, `TauCeti.Slicing.phiMinus_injective`: a slicing is
  determined by the function `E ↦ φ⁺(E)`, and by the function `E ↦ φ⁻(E)`.
* `TauCeti.Slicing.phiPlus_congr`, `TauCeti.Slicing.phiMinus_congr`: invariance under isomorphism.
* `TauCeti.Slicing.phiPlus_shift`, `TauCeti.Slicing.phiMinus_shift`: shifting a nonzero object by
  `n` adds `n` to both extreme phases.
* `TauCeti.Slicing.phiPlus_le_max`, `TauCeti.Slicing.min_le_phiMinus`: the extreme phases of a
  nonzero middle vertex of a distinguished triangle are bounded by those of the outer vertices.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraph after Definition 3.3.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable (s : Slicing C) {E : C}

/-- The first phase `φ₀` of a Harder–Narasimhan filtration of `E` for the slices of `s` with a
factor is the largest phase `φ` such that an object of `P φ` maps nonzero to `E`. -/
theorem isGreatest_phase_zero (F : HNFiltration s.P E) [NeZero F.n] :
    IsGreatest {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} (F.phase 0) := by
  refine ⟨?_, fun φ ⟨A, f, hA, hf⟩ ↦ not_lt.1 fun h ↦
    hf (s.rightOrthogonal_of_phase_lt F (fun j ↦ (F.phase_le_phase_zero j).trans_lt h) f hA)⟩
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_ne_zero F
  exact ⟨_, f, F.mem_factor _, hf⟩

/-- The phase `φᵢ` of a Harder–Narasimhan filtration for the slices of `s` is the smallest phase
`φ` such that the step `Eᵢ₊₁` maps nonzero to an object of `P φ`. -/
theorem isLeast_phase_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) :
    IsLeast {φ | ∃ (B : C) (f : F.obj i.succ ⟶ B), s.P φ B ∧ f ≠ 0} (F.phase i) := by
  refine ⟨?_, fun φ ⟨B, f, hB, hf⟩ ↦ not_lt.1 fun h ↦ hf (s.leftOrthogonal_obj_of_lt_phase F i.succ
    (fun j hj ↦ h.trans_le (F.phase_strictAnti.antitone (Fin.castSucc_lt_succ_iff.1 hj))) f hB)⟩
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  exact ⟨_, g, F.mem_factor i, s.mor₂_ne_zero_of_distTriang F i hT⟩

/-- The last phase `φₙ₋₁`, at the index `⊤`, of a Harder–Narasimhan filtration of `E` for the
slices of `s` with a factor is the smallest phase `φ` such that `E` maps nonzero to an object of
`P φ`. -/
theorem isLeast_phase_last (F : HNFiltration s.P E) [NeZero F.n] :
    IsLeast {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} (F.phase ⊤) := by
  obtain ⟨⟨B, f, hB, hf⟩, h⟩ := s.isLeast_phase_obj_succ F ⊤
  exact ⟨⟨B, F.isoSuccTop.inv ≫ f, hB, by simpa using hf⟩, fun φ ⟨B', g, hB', hg⟩ ↦
    h ⟨B', F.isoSuccTop.hom ≫ g, hB', by simpa using hg⟩⟩

/-- The supremum `φ⁺(E)` of the phases `φ` such that an object of `P φ` maps nonzero to `E`.
When `E` is nonzero it is the largest such phase
(`TauCeti.Slicing.isGreatest_phiPlus`) and the first phase of any Harder–Narasimhan filtration of
`E` (`TauCeti.Slicing.phiPlus_eq_phase`); when `E` is zero the set is empty and `φ⁺(E)` is `0`
(`TauCeti.Slicing.phiPlus_eq_zero_of_isZero`). -/
noncomputable def phiPlus (E : C) : ℝ := sSup {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0}

/-- The infimum `φ⁻(E)` of the phases `φ` such that `E` maps nonzero to an object of `P φ`.
When `E` is nonzero it is the smallest such phase
(`TauCeti.Slicing.isLeast_phiMinus`) and the last phase of any Harder–Narasimhan filtration of `E`
(`TauCeti.Slicing.phiMinus_eq_phase`); when `E` is zero the set is empty and `φ⁻(E)` is `0`
(`TauCeti.Slicing.phiMinus_eq_zero_of_isZero`). -/
noncomputable def phiMinus (E : C) : ℝ := sInf {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0}

/-- `φ⁺(E)` is the supremum of the phases `φ` such that an object of `P φ` maps nonzero to `E`. -/
lemma phiPlus_def : s.phiPlus E = sSup {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} :=
  (rfl)

/-- `φ⁻(E)` is the infimum of the phases `φ` such that `E` maps nonzero to an object of `P φ`. -/
lemma phiMinus_def : s.phiMinus E = sInf {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} :=
  (rfl)

/-- The junk value: `φ⁺` of a zero object is `0`. -/
@[simp]
lemma phiPlus_eq_zero_of_isZero (hE : IsZero E) : s.phiPlus E = 0 := by
  have h : {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf⟩ ↦ hf (hE.eq_of_tgt _ _)
  rw [phiPlus_def, h, Real.sSup_empty]

/-- The junk value: `φ⁻` of a zero object is `0`. -/
@[simp]
lemma phiMinus_eq_zero_of_isZero (hE : IsZero E) : s.phiMinus E = 0 := by
  have h : {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf⟩ ↦ hf (hE.eq_of_src _ _)
  rw [phiMinus_def, h, Real.sInf_empty]

/-- The junk value at the zero object: `φ⁺(0) = 0`. -/
@[simp]
lemma phiPlus_zero : s.phiPlus (0 : C) = 0 :=
  s.phiPlus_eq_zero_of_isZero (isZero_zero C)

/-- The junk value at the zero object: `φ⁻(0) = 0`. -/
@[simp]
lemma phiMinus_zero : s.phiMinus (0 : C) = 0 :=
  s.phiMinus_eq_zero_of_isZero (isZero_zero C)

/-- Isomorphic objects have the same `φ⁺`. -/
theorem phiPlus_congr {E E' : C} (e : E ≅ E') : s.phiPlus E = s.phiPlus E' := by
  rw [phiPlus_def, phiPlus_def]
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, f, hA, hf⟩ ↦ ⟨A, f ≫ e.hom, hA, by simpa using hf⟩,
    fun ⟨A, f, hA, hf⟩ ↦ ⟨A, f ≫ e.inv, hA, by simpa using hf⟩⟩

/-- Isomorphic objects have the same `φ⁻`. -/
theorem phiMinus_congr {E E' : C} (e : E ≅ E') : s.phiMinus E = s.phiMinus E' := by
  rw [phiMinus_def, phiMinus_def]
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨B, f, hB, hf⟩ ↦ ⟨B, e.inv ≫ f, hB, by simpa using hf⟩,
    fun ⟨B, f, hB, hf⟩ ↦ ⟨B, e.hom ≫ f, hB, by simpa using hf⟩⟩

/-- `φ⁺(E)` is the first phase of any Harder–Narasimhan filtration of `E` with a factor. -/
theorem phiPlus_eq_phase (F : HNFiltration s.P E) [NeZero F.n] : s.phiPlus E = F.phase 0 :=
  s.phiPlus_def.trans (s.isGreatest_phase_zero F).csSup_eq

/-- The phase `φᵢ` of a Harder–Narasimhan filtration for the slices of `s` is `φ⁻(Eᵢ₊₁)`. -/
theorem phiMinus_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) :
    s.phiMinus (F.obj i.succ) = F.phase i :=
  s.phiMinus_def.trans (s.isLeast_phase_obj_succ F i).csInf_eq

/-- `φ⁻(E)` is the last phase of any Harder–Narasimhan filtration of `E` with a factor. -/
theorem phiMinus_eq_phase (F : HNFiltration s.P E) [NeZero F.n] : s.phiMinus E = F.phase ⊤ :=
  (s.phiMinus_congr F.isoSuccTop).symm.trans (s.phiMinus_obj_succ F ⊤)

/-- For nonzero `E`, `φ⁺(E)` is the largest phase `φ` such that an object of `P φ` maps nonzero
to `E`. -/
theorem isGreatest_phiPlus (hE : ¬ IsZero E) :
    IsGreatest {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} (s.phiPlus E) := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiPlus_eq_phase F]
  exact s.isGreatest_phase_zero F

/-- For nonzero `E`, `φ⁻(E)` is the smallest phase `φ` such that `E` maps nonzero to an object of
`P φ`. -/
theorem isLeast_phiMinus (hE : ¬ IsZero E) :
    IsLeast {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} (s.phiMinus E) := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiMinus_eq_phase F]
  exact s.isLeast_phase_last F

/-- Every phase of a Harder–Narasimhan filtration of `E` lies between `φ⁻(E)` and `φ⁺(E)`. -/
theorem phase_mem_Icc (F : HNFiltration s.P E) (j : Fin F.n) :
    F.phase j ∈ Set.Icc (s.phiMinus E) (s.phiPlus E) := by
  have := NeZero.of_pos j.pos
  rw [s.phiMinus_eq_phase F, s.phiPlus_eq_phase F]
  exact ⟨F.phase_last_le_phase j, F.phase_le_phase_zero j⟩

/-- `φ⁻(E) ≤ φ⁺(E)`, also for zero `E`, where both are `0`. -/
theorem phiMinus_le_phiPlus (E : C) : s.phiMinus E ≤ s.phiPlus E := by
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  have h := s.phase_mem_Icc F 0
  exact h.1.trans h.2

/-- A nonzero map to `E` from an object of `P φ` forces `φ ≤ φ⁺(E)`. -/
theorem le_phiPlus_of_hom_ne_zero {φ : ℝ} {A : C} (hA : s.P φ A) {f : A ⟶ E} (hf : f ≠ 0) :
    φ ≤ s.phiPlus E :=
  (s.isGreatest_phiPlus fun hE ↦ hf (hE.eq_of_tgt _ _)).2 ⟨A, f, hA, hf⟩

/-- A nonzero map from `E` to an object of `P φ` forces `φ⁻(E) ≤ φ`. -/
theorem phiMinus_le_of_hom_ne_zero {φ : ℝ} {B : C} (hB : s.P φ B) {f : E ⟶ B} (hf : f ≠ 0) :
    s.phiMinus E ≤ φ :=
  (s.isLeast_phiMinus fun hE ↦ hf (hE.eq_of_src _ _)).2 ⟨B, f, hB, hf⟩

/-- No nonzero maps to `E` from an object of a phase above `φ⁺(E)`. -/
theorem hom_eq_zero_of_phiPlus_lt {φ : ℝ} {A : C} (hA : s.P φ A) (h : s.phiPlus E < φ)
    (f : A ⟶ E) : f = 0 :=
  by_contra fun hf ↦ (s.le_phiPlus_of_hom_ne_zero hA hf).not_gt h

/-- No nonzero maps from `E` to an object of a phase below `φ⁻(E)`. -/
theorem hom_eq_zero_of_lt_phiMinus {φ : ℝ} {B : C} (hB : s.P φ B) (h : φ < s.phiMinus E)
    (f : E ⟶ B) : f = 0 :=
  by_contra fun hf ↦ (s.phiMinus_le_of_hom_ne_zero hB hf).not_gt h

/-- A nonzero object of `P φ` has `φ⁺(E) = φ`. -/
theorem phiPlus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiPlus E = φ :=
  (s.phiPlus_eq_phase (HNFiltration.single h hE)).trans (HNFiltration.single_phase ..)

/-- A nonzero object of `P φ` has `φ⁻(E) = φ`. -/
theorem phiMinus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiMinus E = φ :=
  (s.phiMinus_eq_phase (HNFiltration.single h hE)).trans (HNFiltration.single_phase ..)

/-- An object has `φ⁻(E) = φ⁺(E)` exactly when it lies in some slice `P φ`, that is, for nonzero
`E`, when `E` is semistable. For nonzero `E` the phase `φ` is then `φ⁺(E)`
(`TauCeti.Slicing.P_iff_phiMinus_eq_and_phiPlus_eq`). -/
theorem phiMinus_eq_phiPlus_iff : s.phiMinus E = s.phiPlus E ↔ ∃ φ, s.P φ E := by
  by_cases hE : IsZero E
  · exact ⟨fun _ ↦ ⟨0, (s.P 0).prop_of_isZero hE⟩, fun _ ↦ by simp [hE]⟩
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ by rw [s.phiMinus_eq_of_mem hE hφ, s.phiPlus_eq_of_mem hE hφ]⟩
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  have h0 : (⊤ : Fin F.n) = 0 := F.phase_strictAnti.injective
    ((s.phiMinus_eq_phase F).symm.trans (h.trans (s.phiPlus_eq_phase F)))
  obtain ⟨e⟩ := F.nonempty_iso_obj_one_factor_zero
  rw [← h0] at e
  exact ⟨_, (s.P _).prop_of_iso (e.symm ≪≫ F.isoSuccTop) (F.mem_factor _)⟩

/-- A nonzero object lies in `P φ` exactly when both of its extreme phases are `φ`. -/
theorem P_iff_phiMinus_eq_and_phiPlus_eq (hE : ¬ IsZero E) {φ : ℝ} :
    s.P φ E ↔ s.phiMinus E = φ ∧ s.phiPlus E = φ := by
  refine ⟨fun h ↦ ⟨s.phiMinus_eq_of_mem hE h, s.phiPlus_eq_of_mem hE h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := s.phiMinus_eq_phiPlus_iff.1 (h₁.trans h₂.symm)
  rwa [← h₂, s.phiPlus_eq_of_mem hE hψ]

/-- **The phases `φ⁺` determine the slicing**: two slicings with the same value of `φ⁺` at every
object are equal. -/
theorem phiPlus_injective : Function.Injective (phiPlus : Slicing C → C → ℝ) := by
  have key {s t : Slicing C} (h : s.phiPlus = t.phiPlus) (φ : ℝ) : s.P φ ≤ t.P φ := fun E hE ↦ by
    by_cases hE₀ : IsZero E
    · exact (t.P φ).prop_of_isZero hE₀
    have hφ : t.phiPlus E = φ := (congrFun h E).symm.trans (s.phiPlus_eq_of_mem hE₀ hE)
    refine (t.P_iff_phiMinus_eq_and_phiPlus_eq hE₀).2
      ⟨le_antisymm ((t.phiMinus_le_phiPlus E).trans_eq hφ) ?_, hφ⟩
    -- `E` maps nonzero to some `B` in `t.P (φ⁻_t(E))`, for which `φ⁺_s(B) = φ⁺_t(B) = φ⁻_t(E)`.
    obtain ⟨B, f, hB, hf⟩ := (t.isLeast_phiMinus hE₀).1
    rw [← t.phiPlus_eq_of_mem (fun hB₀ ↦ hf (hB₀.eq_of_tgt _ _)) hB, ← h]
    exact s.le_phiPlus_of_hom_ne_zero hE hf
  exact fun s t h ↦ Slicing.ext (funext fun φ ↦ le_antisymm (key h φ) (key h.symm φ))

/-- **The phases `φ⁻` determine the slicing**: two slicings with the same value of `φ⁻` at every
object are equal. -/
theorem phiMinus_injective : Function.Injective (phiMinus : Slicing C → C → ℝ) := by
  have key {s t : Slicing C} (h : s.phiMinus = t.phiMinus) (φ : ℝ) : s.P φ ≤ t.P φ := fun E hE ↦ by
    by_cases hE₀ : IsZero E
    · exact (t.P φ).prop_of_isZero hE₀
    have hφ : t.phiMinus E = φ := (congrFun h E).symm.trans (s.phiMinus_eq_of_mem hE₀ hE)
    refine (t.P_iff_phiMinus_eq_and_phiPlus_eq hE₀).2
      ⟨hφ, le_antisymm ?_ (hφ.symm.trans_le (t.phiMinus_le_phiPlus E))⟩
    -- Some `B` in `t.P (φ⁺_t(E))`, for which `φ⁻_s(B) = φ⁻_t(B) = φ⁺_t(E)`, maps nonzero to `E`.
    obtain ⟨B, f, hB, hf⟩ := (t.isGreatest_phiPlus hE₀).1
    rw [← t.phiMinus_eq_of_mem (fun hB₀ ↦ hf (hB₀.eq_of_src _ _)) hB, ← h]
    exact s.phiMinus_le_of_hom_ne_zero hE hf
  exact fun s t h ↦ Slicing.ext (funext fun φ ↦ le_antisymm (key h φ) (key h.symm φ))

/-- Shifting a nonzero object by `n` adds `n` to `φ⁺`. -/
@[simp]
theorem phiPlus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiPlus (E⟦n⟧) = s.phiPlus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiPlus_eq_phase (F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2), s.phiPlus_eq_phase F,
    F.shift_phase_eq_add, (Fin.cast_eq_zero _ _).2 rfl]

/-- Shifting a nonzero object by `n` adds `n` to `φ⁻`. -/
@[simp]
theorem phiMinus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiMinus (E⟦n⟧) = s.phiMinus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiMinus_eq_phase (F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2), s.phiMinus_eq_phase F,
    F.shift_phase_eq_add, Fin.cast_top]

/-- For a distinguished triangle `A → E → B → A⟦1⟧` with `E` nonzero,
`φ⁺(E) ≤ max (φ⁺(A)) (φ⁺(B))`. -/
theorem phiPlus_le_max (T : Triangle C) (hT : T ∈ distTriang C) (hE : ¬ IsZero T.obj₂) :
    s.phiPlus T.obj₂ ≤ max (s.phiPlus T.obj₁) (s.phiPlus T.obj₃) := by
  by_contra! h
  obtain ⟨A, f, hA, hf⟩ := (s.isGreatest_phiPlus hE).1
  exact hf ((s.P (s.phiPlus T.obj₂)).rightOrthogonal.ext_of_isTriangulatedClosed₂ T hT
    (fun _ g hX ↦ s.hom_eq_zero_of_phiPlus_lt hX ((le_max_left _ _).trans_lt h) g)
    (fun _ g hX ↦ s.hom_eq_zero_of_phiPlus_lt hX ((le_max_right _ _).trans_lt h) g) f hA)

/-- For a distinguished triangle `A → E → B → A⟦1⟧` with `E` nonzero,
`min (φ⁻(A)) (φ⁻(B)) ≤ φ⁻(E)`. -/
theorem min_le_phiMinus (T : Triangle C) (hT : T ∈ distTriang C) (hE : ¬ IsZero T.obj₂) :
    min (s.phiMinus T.obj₁) (s.phiMinus T.obj₃) ≤ s.phiMinus T.obj₂ := by
  by_contra! h
  obtain ⟨B, f, hB, hf⟩ := (s.isLeast_phiMinus hE).1
  exact hf ((s.P (s.phiMinus T.obj₂)).leftOrthogonal.ext_of_isTriangulatedClosed₂ T hT
    (fun _ g hX ↦ s.hom_eq_zero_of_lt_phiMinus hX (h.trans_le (min_le_left _ _)) g)
    (fun _ g hX ↦ s.hom_eq_zero_of_lt_phiMinus hX (h.trans_le (min_le_right _ _)) g) f hB)

end Slicing

end TauCeti
