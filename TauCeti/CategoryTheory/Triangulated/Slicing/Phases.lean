/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Basic
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The extreme phases of an object of a slicing

Let `s` be a slicing of a pretriangulated category `C`. Every object `E` has a
Harder–Narasimhan filtration `0 = E₀ → E₁ → ⋯ → Eₙ ≅ E` with factors `A₀, …, Aₙ₋₁`, where
`Aᵢ ∈ P(φᵢ)` and `φ₀ > ⋯ > φₙ₋₁`. For nonzero `E` the first and last phases `φ₀` and `φₙ₋₁` do
not depend on the filtration (Bridgeland, the paragraph after Definition 3.3): `φ₀` is the largest
phase `φ` with a nonzero map from an object of `P φ` to `E`, and `φₙ₋₁` is the smallest phase `φ`
with a nonzero map from `E` to an object of `P φ`. They are the extreme phases `φ⁺(E)` and
`φ⁻(E)`.

A property of objects that contains the zero objects and is closed under isomorphisms and
extensions holds for an object as soon as it holds for the factors of one of its filtrations
(`TauCeti.HNFiltration.prop_of_forall_factor`). For the orthogonals of a slice this gives
`TauCeti.Slicing.rightOrthogonal_of_phase_lt` and `TauCeti.Slicing.leftOrthogonal_of_lt_phase`:
an object whose phases all lie below `φ` receives no nonzero map from `P φ`, and one whose phases
all lie above `φ` has no nonzero map to `P φ`.

## Main definitions

* `TauCeti.Slicing.phiPlus s E`, `TauCeti.Slicing.phiMinus s E`: the supremum of the phases of
  objects of a slice with a nonzero map to `E`, and the infimum of those with a nonzero map from
  `E`. They are the first and last phases of any Harder–Narasimhan filtration of `E`, and `0`
  when `E` is zero.

## Main results

* `TauCeti.Slicing.phiPlus_eq_phase`, `TauCeti.Slicing.phiMinus_eq_phase`: the extreme phases
  can be read off any filtration with at least one factor.
* `TauCeti.Slicing.isGreatest_phiPlus`, `TauCeti.Slicing.isLeast_phiMinus`: for nonzero `E`,
  `φ⁺(E)` is the largest phase of an object of a slice with a nonzero map to `E`, and `φ⁻(E)` the
  smallest phase of an object of a slice with a nonzero map from `E`.
* `TauCeti.Slicing.hom_eq_zero_of_phiPlus_lt`, `TauCeti.Slicing.hom_eq_zero_of_lt_phiMinus`:
  no nonzero maps into `E` from phases above `φ⁺(E)`, nor out of `E` to phases below `φ⁻(E)`;
  equivalently `TauCeti.Slicing.le_phiPlus_of_hom_ne_zero` and
  `TauCeti.Slicing.phiMinus_le_of_hom_ne_zero`.
* `TauCeti.Slicing.exists_hom_from_factor_zero_ne_zero`,
  `TauCeti.Slicing.exists_hom_to_factor_last_ne_zero`: the first factor of a filtration maps
  nonzero to `E`, and `E` maps nonzero to the last factor. The second is the last case of
  `TauCeti.Slicing.map_to_factor_ne_zero`: in every distinguished triangle
  `Eᵢ → Eᵢ₊₁ → Aᵢ → Eᵢ⟦1⟧` on the map `Eᵢ → Eᵢ₊₁` of a filtration, the map `Eᵢ₊₁ → Aᵢ` is
  nonzero.
* `TauCeti.Slicing.phiMinus_le_phiPlus`: `φ⁻(E) ≤ φ⁺(E)`.
* `TauCeti.Slicing.phiMinus_eq_phiPlus_iff`: `φ⁻(E) = φ⁺(E)` exactly when `E` lies in some slice
  `P φ`. For nonzero `E`, `TauCeti.Slicing.P_iff_phiMinus_eq_and_phiPlus_eq` says that `E ∈ P φ`
  exactly when both extreme phases are `φ`.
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

namespace HNFiltration

variable {P : ℝ → ObjectProperty C} {E : C}

/-- A property `Q` that contains the zero objects and is closed under isomorphisms and extensions
holds for every step `Eᵢ` of a Harder–Narasimhan filtration whose factors `A₀, …, Aᵢ₋₁` all
have `Q`. -/
lemma prop_obj_of_forall_factor (F : HNFiltration P E) (Q : ObjectProperty C) [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] (i : Fin (F.n + 1))
    (hi : ∀ j : Fin F.n, j.castSucc < i → Q (F.factor j)) : Q (F.obj i) := by
  induction i using Fin.induction with
  | zero => exact Q.prop_of_isZero F.isZero_obj_zero
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    exact Q.ext_of_isTriangulatedClosed₂ _ hT (ih fun j hj ↦ hi j (hj.trans Fin.castSucc_lt_succ))
      (hi i Fin.castSucc_lt_succ)

/-- A property `Q` that contains the zero objects and is closed under isomorphisms and extensions
holds for `E` when it holds for every factor of a Harder–Narasimhan filtration of `E`. -/
lemma prop_of_forall_factor (F : HNFiltration P E) (Q : ObjectProperty C) [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] (h : ∀ j, Q (F.factor j)) : Q E :=
  Q.prop_of_iso F.isoTop (F.prop_obj_of_forall_factor Q _ fun j _ ↦ h j)

end HNFiltration

namespace Slicing

variable (s : Slicing C) {E : C}

/-- An object with a Harder–Narasimhan filtration whose phases are all less than `φ` is right
orthogonal to `P φ`: it receives no nonzero map from an object of `P φ`. -/
theorem rightOrthogonal_of_phase_lt (F : HNFiltration s.P E) {φ : ℝ} (h : ∀ j, F.phase j < φ) :
    (s.P φ).rightOrthogonal E :=
  F.prop_of_forall_factor _ fun j _ f hA ↦ s.hom_eq_zero (h j) hA (F.mem_factor j) f

/-- An object with a Harder–Narasimhan filtration whose phases are all greater than `φ` is left
orthogonal to `P φ`: it has no nonzero map to an object of `P φ`. -/
theorem leftOrthogonal_of_lt_phase (F : HNFiltration s.P E) {φ : ℝ} (h : ∀ j, φ < F.phase j) :
    (s.P φ).leftOrthogonal E :=
  F.prop_of_forall_factor _ fun j _ f hB ↦ s.hom_eq_zero (h j) (F.mem_factor j) hB f

/-- In every distinguished triangle `Eᵢ → Eᵢ₊₁ → Aᵢ → Eᵢ⟦1⟧` on the map `Eᵢ → Eᵢ₊₁` of a
Harder–Narasimhan filtration, the map `Eᵢ₊₁ → Aᵢ` is nonzero. -/
theorem map_to_factor_ne_zero (F : HNFiltration s.P E) (i : Fin F.n)
    {g : F.obj i.succ ⟶ F.factor i} {k : F.factor i ⟶ (F.obj i.castSucc)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (F.mor i) g k ∈ distTriang C) : g ≠ 0 := fun hg ↦ by
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ hT (𝟙 _) (by simpa using hg)
  -- `F.shift 1 _` has the steps `Eⱼ⟦1⟧` and the factors `Aⱼ⟦1⟧` of phases `φⱼ + 1`
  -- (`HNFiltration.shift_obj`, `shift_factor`, `shift_phase`); for `j < i`, `φⱼ + 1 > φᵢ`
  have hu0 : u = 0 := (F.shift 1 fun φ X ↦ (s.shift_int_iff φ _ X).2).prop_obj_of_forall_factor
    (s.P (F.phase i)).leftOrthogonal i.castSucc (fun j hj _ f hB ↦
      s.hom_eq_zero (φ₁ := F.phase j + ((1 : ℤ) : ℝ))
        (by have := F.phase_strictAnti (Fin.castSucc_lt_castSucc_iff.1 hj); push_cast; linarith)
        ((s.shift_int_iff _ _ _).2 (F.mem_factor j)) hB f) u (F.mem_factor i)
  exact F.not_isZero_factor i ((IsZero.iff_id_eq_zero _).2 (hu.trans (by rw [hu0, comp_zero])))

/-- There is a nonzero map from the step `E₁` of a Harder–Narasimhan filtration to every step
`Eᵢ` with `0 < i`, including `E₁` itself. -/
theorem exists_hom_from_obj_one_ne_zero (F : HNFiltration s.P E) (hn : 0 < F.n)
    (i : Fin (F.n + 1)) (hi : 0 < i) : ∃ f : F.obj (⟨0, hn⟩ : Fin F.n).succ ⟶ F.obj i, f ≠ 0 := by
  obtain ⟨e⟩ := F.nonempty_iso_obj_one_factor_zero hn
  induction i using Fin.induction with
  | zero => exact absurd hi (lt_irrefl _)
  | succ i ih =>
    by_cases h0 : i = ⟨0, hn⟩
    · subst h0
      exact ⟨𝟙 _, fun h ↦ F.not_isZero_factor _ (((IsZero.iff_id_eq_zero _).2 h).of_iso e.symm)⟩
    have hi' : 0 < i.castSucc := by
      rw [Fin.lt_def]
      exact Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext (by simpa using h))
    obtain ⟨f, hf⟩ := ih hi'
    refine ⟨f ≫ F.mor i, fun h ↦ hf ?_⟩
    obtain ⟨g, k, hT⟩ := F.exists_distTriang i
    obtain ⟨u, rfl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f h
    have hle : F.phase i ≤ F.phase ⟨0, hn⟩ := F.phase_le_phase_zero i
    rw [s.hom_eq_zero (φ₂ := F.phase i + ((-1 : ℤ) : ℝ)) (by push_cast; linarith)
      ((s.P _).prop_of_iso e.symm (F.mem_factor _)) ((s.shift_int_iff _ _ _).2 (F.mem_factor i))
      u, zero_comp]

/-- The first factor `A₀` of a Harder–Narasimhan filtration maps nonzero to the filtered
object. -/
theorem exists_hom_from_factor_zero_ne_zero (F : HNFiltration s.P E) (hn : 0 < F.n) :
    ∃ f : F.factor ⟨0, hn⟩ ⟶ E, f ≠ 0 := by
  obtain ⟨e⟩ := F.nonempty_iso_obj_one_factor_zero hn
  obtain ⟨f, hf⟩ := s.exists_hom_from_obj_one_ne_zero F hn (Fin.last F.n)
    (by rw [Fin.lt_def]; simpa using hn)
  refine ⟨e.inv ≫ f ≫ F.isoTop.hom, fun h ↦ hf ?_⟩
  rw [← cancel_epi e.inv, ← cancel_mono F.isoTop.hom]
  simpa using h

/-- The filtered object maps nonzero to the last factor `Aₙ₋₁` of a Harder–Narasimhan
filtration. -/
theorem exists_hom_to_factor_last_ne_zero (F : HNFiltration s.P E) (hn : 0 < F.n) :
    ∃ f : E ⟶ F.factor ⟨F.n - 1, by omega⟩, f ≠ 0 := by
  set i : Fin F.n := ⟨F.n - 1, by omega⟩
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  let e := F.isoTopOfEq (j := i.succ) (Fin.ext (by simp [i]; omega))
  exact ⟨e.inv ≫ g, fun h ↦ s.map_to_factor_ne_zero F _ hT (by simpa using e.hom ≫= h)⟩

/-- An object with a Harder–Narasimhan filtration with a factor is nonzero. -/
theorem not_isZero_of_n_pos (F : HNFiltration s.P E) (hn : 0 < F.n) : ¬ IsZero E := fun hE ↦ by
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_ne_zero F hn
  exact hf (hE.eq_of_tgt _ _)

/-- The first phase `φ₀` of a Harder–Narasimhan filtration of `E` with a factor is the largest
phase `φ` such that an object of `P φ` maps nonzero to `E`. -/
theorem isGreatest_phase_zero (F : HNFiltration s.P E) (hn : 0 < F.n) :
    IsGreatest {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} (F.phase ⟨0, hn⟩) := by
  refine ⟨?_, fun φ ⟨A, f, hA, hf⟩ ↦ not_lt.1 fun h ↦
    hf (s.rightOrthogonal_of_phase_lt F (fun j ↦ (F.phase_le_phase_zero j).trans_lt h) f hA)⟩
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_ne_zero F hn
  exact ⟨_, f, F.mem_factor _, hf⟩

/-- The last phase `φₙ₋₁` of a Harder–Narasimhan filtration of `E` with a factor is the smallest
phase `φ` such that `E` maps nonzero to an object of `P φ`. -/
theorem isLeast_phase_last (F : HNFiltration s.P E) (hn : 0 < F.n) :
    IsLeast {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} (F.phase ⟨F.n - 1, by omega⟩) := by
  refine ⟨?_, fun φ ⟨B, f, hB, hf⟩ ↦ not_lt.1 fun h ↦
    hf (s.leftOrthogonal_of_lt_phase F (fun j ↦ h.trans_le (F.phase_last_le_phase j)) f hB)⟩
  obtain ⟨f, hf⟩ := s.exists_hom_to_factor_last_ne_zero F hn
  exact ⟨_, f, F.mem_factor _, hf⟩

/-- The largest phase `φ⁺(E)` of `E`: the supremum of the phases `φ` such that an object of `P φ`
maps nonzero to `E`. It is the first phase of any Harder–Narasimhan filtration of `E` when `E` is
nonzero (`TauCeti.Slicing.phiPlus_eq_phase`), and `0` when `E` is zero
(`TauCeti.Slicing.phiPlus_eq_zero_of_isZero`). -/
noncomputable def phiPlus (E : C) : ℝ := sSup {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0}

/-- The smallest phase `φ⁻(E)` of `E`: the infimum of the phases `φ` such that `E` maps nonzero to
an object of `P φ`. It is the last phase of any Harder–Narasimhan filtration of `E` when `E` is
nonzero (`TauCeti.Slicing.phiMinus_eq_phase`), and `0` when `E` is zero
(`TauCeti.Slicing.phiMinus_eq_zero_of_isZero`). -/
noncomputable def phiMinus (E : C) : ℝ := sInf {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0}

/-- The junk value: `φ⁺` of a zero object is `0`. -/
@[simp]
lemma phiPlus_eq_zero_of_isZero (hE : IsZero E) : s.phiPlus E = 0 := by
  have h : {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf⟩ ↦ hf (hE.eq_of_tgt _ _)
  rw [phiPlus, h, Real.sSup_empty]

/-- The junk value: `φ⁻` of a zero object is `0`. -/
@[simp]
lemma phiMinus_eq_zero_of_isZero (hE : IsZero E) : s.phiMinus E = 0 := by
  have h : {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf⟩ ↦ hf (hE.eq_of_src _ _)
  rw [phiMinus, h, Real.sInf_empty]

/-- The junk value at the zero object: `φ⁺(0) = 0`. -/
@[simp]
lemma phiPlus_zero : s.phiPlus (0 : C) = 0 :=
  s.phiPlus_eq_zero_of_isZero (isZero_zero C)

/-- The junk value at the zero object: `φ⁻(0) = 0`. -/
@[simp]
lemma phiMinus_zero : s.phiMinus (0 : C) = 0 :=
  s.phiMinus_eq_zero_of_isZero (isZero_zero C)

/-- `φ⁺(E)` is the first phase of any Harder–Narasimhan filtration of `E` with a factor. -/
theorem phiPlus_eq_phase (F : HNFiltration s.P E) (hn : 0 < F.n) :
    s.phiPlus E = F.phase ⟨0, hn⟩ :=
  (s.isGreatest_phase_zero F hn).csSup_eq

/-- `φ⁻(E)` is the last phase of any Harder–Narasimhan filtration of `E` with a factor. -/
theorem phiMinus_eq_phase (F : HNFiltration s.P E) (hn : 0 < F.n) :
    s.phiMinus E = F.phase ⟨F.n - 1, by omega⟩ :=
  (s.isLeast_phase_last F hn).csInf_eq

/-- For nonzero `E`, `φ⁺(E)` is the largest phase `φ` such that an object of `P φ` maps nonzero
to `E`. -/
theorem isGreatest_phiPlus (hE : ¬ IsZero E) :
    IsGreatest {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} (s.phiPlus E) := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  rw [s.phiPlus_eq_phase F (F.n_pos hE)]
  exact s.isGreatest_phase_zero F (F.n_pos hE)

/-- For nonzero `E`, `φ⁻(E)` is the smallest phase `φ` such that `E` maps nonzero to an object of
`P φ`. -/
theorem isLeast_phiMinus (hE : ¬ IsZero E) :
    IsLeast {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} (s.phiMinus E) := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  rw [s.phiMinus_eq_phase F (F.n_pos hE)]
  exact s.isLeast_phase_last F (F.n_pos hE)

/-- Isomorphic objects have the same `φ⁺`. -/
theorem phiPlus_congr {E E' : C} (e : E ≅ E') : s.phiPlus E = s.phiPlus E' := by
  by_cases hE : IsZero E
  · simp [hE, hE.of_iso e.symm]
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have hn' := (F.ofIso e).n_pos fun h ↦ hE (h.of_iso e)
  -- `ofIso` keeps `n := F.n` by definition, so `ofIso_phase`, stated over `Fin F.n`, applies
  -- to the indices of `F.ofIso e` by `exact` (a `rw` could not change the index type)
  exact (s.phiPlus_eq_phase F (F.n_pos hE)).trans
    ((F.ofIso_phase e _).symm.trans (s.phiPlus_eq_phase (F.ofIso e) hn').symm)

/-- Isomorphic objects have the same `φ⁻`. -/
theorem phiMinus_congr {E E' : C} (e : E ≅ E') : s.phiMinus E = s.phiMinus E' := by
  by_cases hE : IsZero E
  · simp [hE, hE.of_iso e.symm]
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have hn' := (F.ofIso e).n_pos fun h ↦ hE (h.of_iso e)
  -- `ofIso` keeps `n := F.n` by definition, so `ofIso_phase`, stated over `Fin F.n`, applies
  -- to the indices of `F.ofIso e` by `exact` (a `rw` could not change the index type)
  exact (s.phiMinus_eq_phase F (F.n_pos hE)).trans
    ((F.ofIso_phase e _).symm.trans (s.phiMinus_eq_phase (F.ofIso e) hn').symm)

/-- Every phase of a Harder–Narasimhan filtration of `E` lies between `φ⁻(E)` and `φ⁺(E)`. -/
theorem phase_mem_Icc (F : HNFiltration s.P E) (j : Fin F.n) :
    F.phase j ∈ Set.Icc (s.phiMinus E) (s.phiPlus E) := by
  rw [s.phiMinus_eq_phase F j.pos, s.phiPlus_eq_phase F j.pos]
  exact ⟨F.phase_last_le_phase j, F.phase_le_phase_zero j⟩

/-- `φ⁻(E) ≤ φ⁺(E)`, also for zero `E`, where both are `0`. -/
theorem phiMinus_le_phiPlus (E : C) : s.phiMinus E ≤ s.phiPlus E := by
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have h := s.phase_mem_Icc F ⟨0, F.n_pos hE⟩
  exact h.1.trans h.2

/-- No nonzero maps to `E` from an object of a phase above `φ⁺(E)`. -/
theorem hom_eq_zero_of_phiPlus_lt {φ : ℝ} {A : C} (hA : s.P φ A) (h : s.phiPlus E < φ)
    (f : A ⟶ E) : f = 0 := by
  by_cases hE : IsZero E
  · exact hE.eq_of_tgt _ _
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  exact s.rightOrthogonal_of_phase_lt F (fun j ↦ (s.phase_mem_Icc F j).2.trans_lt h) f hA

/-- No nonzero maps from `E` to an object of a phase below `φ⁻(E)`. -/
theorem hom_eq_zero_of_lt_phiMinus {φ : ℝ} {B : C} (hB : s.P φ B) (h : φ < s.phiMinus E)
    (f : E ⟶ B) : f = 0 := by
  by_cases hE : IsZero E
  · exact hE.eq_of_src _ _
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  exact s.leftOrthogonal_of_lt_phase F (fun j ↦ h.trans_le (s.phase_mem_Icc F j).1) f hB

/-- A nonzero map to `E` from an object of `P φ` forces `φ ≤ φ⁺(E)`. -/
theorem le_phiPlus_of_hom_ne_zero {φ : ℝ} {A : C} (hA : s.P φ A) {f : A ⟶ E} (hf : f ≠ 0) :
    φ ≤ s.phiPlus E :=
  not_lt.1 fun h ↦ hf (s.hom_eq_zero_of_phiPlus_lt hA h f)

/-- A nonzero map from `E` to an object of `P φ` forces `φ⁻(E) ≤ φ`. -/
theorem phiMinus_le_of_hom_ne_zero {φ : ℝ} {B : C} (hB : s.P φ B) {f : E ⟶ B} (hf : f ≠ 0) :
    s.phiMinus E ≤ φ :=
  not_lt.1 fun h ↦ hf (s.hom_eq_zero_of_lt_phiMinus hB h f)

/-- A nonzero object of `P φ` has `φ⁺(E) = φ`. -/
theorem phiPlus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiPlus E = φ :=
  (s.phiPlus_eq_phase _ (HNFiltration.single_n h hE).ge).trans (HNFiltration.single_phase ..)

/-- A nonzero object of `P φ` has `φ⁻(E) = φ`. -/
theorem phiMinus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiMinus E = φ :=
  (s.phiMinus_eq_phase _ (HNFiltration.single_n h hE).ge).trans (HNFiltration.single_phase ..)

/-- An object has `φ⁻(E) = φ⁺(E)` exactly when it lies in some slice `P φ`, that is, for nonzero
`E`, when `E` is semistable. For nonzero `E` the phase `φ` is then `φ⁺(E)`
(`TauCeti.Slicing.P_iff_phiMinus_eq_and_phiPlus_eq`). -/
theorem phiMinus_eq_phiPlus_iff : s.phiMinus E = s.phiPlus E ↔ ∃ φ, s.P φ E := by
  by_cases hE : IsZero E
  · exact ⟨fun _ ↦ ⟨0, (s.P 0).prop_of_isZero hE⟩, fun _ ↦ by simp [hE]⟩
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ by rw [s.phiMinus_eq_of_mem hE hφ, s.phiPlus_eq_of_mem hE hφ]⟩
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have hn := F.n_pos hE
  rw [s.phiMinus_eq_phase F hn, s.phiPlus_eq_phase F hn] at h
  have h1 : F.n = 1 := by
    have := congrArg Fin.val (F.phase_strictAnti.injective h)
    simp only at this
    omega
  obtain ⟨e⟩ := F.nonempty_iso_obj_one_factor_zero hn
  exact ⟨_, (s.P _).prop_of_iso (e.symm ≪≫ F.isoTopOfEq (Fin.ext (by simp; omega)))
    (F.mem_factor _)⟩

/-- A nonzero object lies in `P φ` exactly when both of its extreme phases are `φ`. -/
theorem P_iff_phiMinus_eq_and_phiPlus_eq (hE : ¬ IsZero E) {φ : ℝ} :
    s.P φ E ↔ s.phiMinus E = φ ∧ s.phiPlus E = φ := by
  refine ⟨fun h ↦ ⟨s.phiMinus_eq_of_mem hE h, s.phiPlus_eq_of_mem hE h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := s.phiMinus_eq_phiPlus_iff.1 (h₁.trans h₂.symm)
  rwa [← h₂, s.phiPlus_eq_of_mem hE hψ]

/-- Shifting a nonzero object by `n` adds `n` to `φ⁺`. -/
@[simp]
theorem phiPlus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiPlus (E⟦n⟧) = s.phiPlus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  let G := F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2
  have hn' := G.n_pos fun h ↦ hE (IsZero.of_full_of_faithful_of_isZero (shiftFunctor C n) _ h)
  rw [s.phiPlus_eq_phase G hn', s.phiPlus_eq_phase F (F.n_pos hE)]
  -- `shift` keeps `n := F.n` by definition (`HNFiltration.shift_n`), so `shift_phase`,
  -- stated over `Fin F.n`, applies to the indices of `G` by `exact`
  exact F.shift_phase n _ _

/-- Shifting a nonzero object by `n` adds `n` to `φ⁻`. -/
@[simp]
theorem phiMinus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiMinus (E⟦n⟧) = s.phiMinus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  let G := F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2
  have hn' := G.n_pos fun h ↦ hE (IsZero.of_full_of_faithful_of_isZero (shiftFunctor C n) _ h)
  rw [s.phiMinus_eq_phase G hn', s.phiMinus_eq_phase F (F.n_pos hE)]
  -- `shift` keeps `n := F.n` by definition (`HNFiltration.shift_n`), so `shift_phase`,
  -- stated over `Fin F.n`, applies to the indices of `G` by `exact`
  exact F.shift_phase n _ _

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
