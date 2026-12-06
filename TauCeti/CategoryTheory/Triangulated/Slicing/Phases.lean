/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Basic
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# The extreme phases of an object of a slicing

Let `s` be a slicing of a pretriangulated category `C`. Every object `E` has a
Harder–Narasimhan filtration `0 = E₀ → E₁ → ⋯ → Eₙ ≅ E` with factors `A₀, …, Aₙ₋₁`, where
`Aᵢ ∈ P(φᵢ)` and `φ₀ > ⋯ > φₙ₋₁`. For nonzero `E` the first and last phases `φ₀` and `φₙ₋₁` do
not depend on the filtration (Bridgeland, the paragraph after Definition 3.3): `φ₀` is the largest
phase `φ` with a nonzero map from an object of `P φ` to `E`, and `φₙ₋₁` is the smallest phase `φ`
with a nonzero map from `E` to an object of `P φ`. They are the extreme phases `φ⁺(E)` and
`φ⁻(E)`.

Both characterisations rest on two vanishing statements, proved by induction along the filtration
with Mathlib's closure of orthogonals under extensions: `E` lies in the right orthogonal of `P φ`
when `φ` is above every phase of the filtration, and in the left orthogonal of `P φ` when `φ` is
below every phase of the filtration.

## Main definitions

* `TauCeti.Slicing.phiPlus s E`, `TauCeti.Slicing.phiMinus s E`: the first and last phases of any
  Harder–Narasimhan filtration of `E`, and `0` when `E` is zero.

## Main results

* `TauCeti.Slicing.phiPlus_eq_phase`, `TauCeti.Slicing.phiMinus_eq_phase`: the extreme phases
  can be read off any filtration with at least one factor.
* `TauCeti.Slicing.phiMinus_le_phiPlus`: `φ⁻(E) ≤ φ⁺(E)`.
* `TauCeti.Slicing.hom_eq_zero_of_phiPlus_lt`, `TauCeti.Slicing.hom_eq_zero_of_lt_phiMinus`:
  no nonzero maps into `E` from phases above `φ⁺(E)`, nor out of `E` to phases below `φ⁻(E)`;
  equivalently `TauCeti.Slicing.le_phiPlus_of_hom_ne_zero` and
  `TauCeti.Slicing.phiMinus_le_of_hom_ne_zero`.
* `TauCeti.Slicing.exists_hom_from_phiPlus_ne_zero`,
  `TauCeti.Slicing.exists_hom_to_phiMinus_ne_zero`: for nonzero `E` these bounds are attained.
  The first factor of any filtration maps nonzero to `E`
  (`TauCeti.Slicing.exists_hom_from_factor_zero_ne_zero`), and `E` maps nonzero to the last factor
  (`TauCeti.Slicing.exists_hom_to_factor_last_ne_zero`).
* `TauCeti.Slicing.phiMinus_eq_phiPlus_iff`: `φ⁻(E) = φ⁺(E)` exactly when `E` lies in some slice
  `P φ`, that is, for nonzero `E`, when `E` is semistable.
* `TauCeti.Slicing.phiPlus_congr`, `TauCeti.Slicing.phiMinus_congr`: invariance under isomorphism.
* `TauCeti.Slicing.phiPlus_shift`, `TauCeti.Slicing.phiMinus_shift`: shifting by `n` adds `n`.
* `TauCeti.Slicing.phiPlus_le_max`, `TauCeti.Slicing.min_le_phiMinus`: the extreme phases of a
  nonzero middle vertex of a distinguished triangle are bounded by those of the outer vertices.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, the paragraph after Definition 3.3.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable (s : Slicing C) {E : C}

/-- A step `Eᵢ` of a Harder–Narasimhan filtration whose factors `A₀, …, Aᵢ₋₁` have phases less
than `φ` is right orthogonal to `P φ`: it receives no nonzero map from an object of `P φ`. -/
theorem rightOrthogonal_obj_of_phase_lt (F : HNFiltration s.P E) {φ : ℝ} (i : Fin (F.n + 1))
    (hi : ∀ j : Fin F.n, j.castSucc < i → F.phase j < φ) : (s.P φ).rightOrthogonal (F.obj i) := by
  induction i using Fin.induction with
  | zero => exact fun _ _ _ ↦ F.isZero_obj_zero.eq_of_tgt _ _
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    exact ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hT
      (ih fun j hj ↦ hi j (hj.trans Fin.castSucc_lt_succ))
      (fun _ f hA ↦ s.hom_eq_zero (hi i Fin.castSucc_lt_succ) hA (F.mem_factor i) f)

/-- A step `Eᵢ` of a Harder–Narasimhan filtration whose factors `A₀, …, Aᵢ₋₁` have phases greater
than `φ` is left orthogonal to `P φ`: it has no nonzero map to an object of `P φ`. -/
theorem leftOrthogonal_obj_of_lt_phase (F : HNFiltration s.P E) {φ : ℝ} (i : Fin (F.n + 1))
    (hi : ∀ j : Fin F.n, j.castSucc < i → φ < F.phase j) : (s.P φ).leftOrthogonal (F.obj i) := by
  induction i using Fin.induction with
  | zero => exact fun _ _ _ ↦ F.isZero_obj_zero.eq_of_src _ _
  | succ i ih =>
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    exact ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hT
      (ih fun j hj ↦ hi j (hj.trans Fin.castSucc_lt_succ))
      (fun _ f hB ↦ s.hom_eq_zero (hi i Fin.castSucc_lt_succ) (F.mem_factor i) hB f)

/-- An object with a Harder–Narasimhan filtration whose phases are all less than `φ` is right
orthogonal to `P φ`. -/
theorem rightOrthogonal_of_phase_lt (F : HNFiltration s.P E) {φ : ℝ} (h : ∀ j, F.phase j < φ) :
    (s.P φ).rightOrthogonal E :=
  ObjectProperty.prop_of_iso _ F.isoTop (s.rightOrthogonal_obj_of_phase_lt F _ fun j _ ↦ h j)

/-- An object with a Harder–Narasimhan filtration whose phases are all greater than `φ` is left
orthogonal to `P φ`. -/
theorem leftOrthogonal_of_lt_phase (F : HNFiltration s.P E) {φ : ℝ} (h : ∀ j, φ < F.phase j) :
    (s.P φ).leftOrthogonal E :=
  ObjectProperty.prop_of_iso _ F.isoTop (s.leftOrthogonal_obj_of_lt_phase F _ fun j _ ↦ h j)

/-- There is a nonzero map from the step `E₁` of a Harder–Narasimhan filtration to every step
`Eᵢ` with `0 < i`, including `E₁` itself. -/
theorem exists_hom_obj_ne_zero (F : HNFiltration s.P E) (hn : 0 < F.n) (i : Fin (F.n + 1))
    (hi : 0 < i) : ∃ f : F.obj (⟨0, hn⟩ : Fin F.n).succ ⟶ F.obj i, f ≠ 0 := by
  obtain ⟨e⟩ := F.nonempty_iso_factor_zero hn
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
    have hle : F.phase i ≤ F.phase ⟨0, hn⟩ :=
      F.phase_strictAnti.antitone (Fin.le_def.2 (Nat.zero_le _))
    rw [s.hom_eq_zero (φ₂ := F.phase i + ((-1 : ℤ) : ℝ)) (by push_cast; linarith)
      ((s.P _).prop_of_iso e.symm (F.mem_factor _)) ((s.shift_int_iff _ _ _).2 (F.mem_factor i))
      u, zero_comp]

/-- The first factor `A₀` of a Harder–Narasimhan filtration maps nonzero to the filtered
object. -/
theorem exists_hom_from_factor_zero_ne_zero (F : HNFiltration s.P E) (hn : 0 < F.n) :
    ∃ f : F.factor ⟨0, hn⟩ ⟶ E, f ≠ 0 := by
  obtain ⟨e⟩ := F.nonempty_iso_factor_zero hn
  obtain ⟨f, hf⟩ := s.exists_hom_obj_ne_zero F hn (Fin.last F.n)
    (by rw [Fin.lt_def]; simpa using hn)
  refine ⟨e.inv ≫ f ≫ F.isoTop.hom, fun h ↦ hf ?_⟩
  rw [← cancel_epi e.inv, ← cancel_mono F.isoTop.hom]
  simpa using h

/-- The filtered object maps nonzero to the last factor `Aₙ₋₁` of a Harder–Narasimhan
filtration. -/
theorem exists_hom_to_factor_last_ne_zero (F : HNFiltration s.P E) (hn : 0 < F.n) :
    ∃ f : E ⟶ F.factor ⟨F.n - 1, by omega⟩, f ≠ 0 := by
  set i : Fin F.n := ⟨F.n - 1, by omega⟩
  have hi : i.succ = Fin.last F.n := Fin.ext (by simp [i]; omega)
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  refine ⟨F.isoTop.inv ≫ eqToHom (congrArg F.obj hi.symm) ≫ g, fun h ↦ ?_⟩
  rw [← Category.assoc, ← cancel_epi (eqToHom (congrArg F.obj hi) ≫ F.isoTop.hom),
    comp_zero] at h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] at h
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ hT (𝟙 _) (by simpa using h)
  have hu0 : u = 0 := s.leftOrthogonal_obj_of_lt_phase
    (F.shift 1 fun φ X ↦ (s.shift_int_iff φ _ X).2) (φ := F.phase i) i.castSucc
    (fun j _ ↦ by
      have hj : j.val ≤ F.n - 1 := by
        have := j.isLt
        simp only [HNFiltration.shift_n] at this
        omega
      have : F.phase i ≤ F.phase j := F.phase_strictAnti.antitone (Fin.le_def.2 hj)
      -- `HNFiltration.shift_phase` does not fire through the index in `Fin (F.shift 1 _).n`
      change F.phase i < F.phase j + ((1 : ℤ) : ℝ)
      push_cast
      linarith) u (F.mem_factor i)
  exact F.not_isZero_factor i ((IsZero.iff_id_eq_zero _).2 (hu.trans (by rw [hu0, comp_zero])))

/-- An object with a Harder–Narasimhan filtration with a factor is nonzero. -/
theorem not_isZero_of_n_pos (F : HNFiltration s.P E) (hn : 0 < F.n) : ¬ IsZero E := fun hE ↦ by
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_ne_zero F hn
  exact hf (hE.eq_of_tgt _ _)

/-- The first phase of a Harder–Narasimhan filtration `G` of `E` is at most that of any other
filtration `F`; `TauCeti.Slicing.phiPlus_eq_phase` gives equality. -/
private theorem phase_zero_le_phase_zero (F G : HNFiltration s.P E) (hF : 0 < F.n) (hG : 0 < G.n) :
    G.phase ⟨0, hG⟩ ≤ F.phase ⟨0, hF⟩ := by
  by_contra! h
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_ne_zero G hG
  exact hf (s.rightOrthogonal_of_phase_lt F (fun j ↦ lt_of_le_of_lt
    (F.phase_strictAnti.antitone (Fin.le_def.2 (Nat.zero_le _))) h) f (G.mem_factor _))

/-- The last phase of a Harder–Narasimhan filtration `F` of `E` is at most that of any other
filtration `G`; `TauCeti.Slicing.phiMinus_eq_phase` gives equality. -/
private theorem phase_last_le_phase_last (F G : HNFiltration s.P E) (hF : 0 < F.n) (hG : 0 < G.n) :
    F.phase ⟨F.n - 1, by omega⟩ ≤ G.phase ⟨G.n - 1, by omega⟩ := by
  by_contra! h
  obtain ⟨f, hf⟩ := s.exists_hom_to_factor_last_ne_zero G hG
  exact hf (s.leftOrthogonal_of_lt_phase F (fun j ↦ lt_of_lt_of_le h
    (F.phase_strictAnti.antitone (Fin.le_def.2 (by simp; omega)))) f (G.mem_factor _))

open Classical in
/-- The largest phase `φ⁺(E)` of `E`: the first phase of any Harder–Narasimhan filtration of `E`
(`TauCeti.Slicing.phiPlus_eq_phase`) when `E` is nonzero, and `0` when `E` is zero. -/
noncomputable def phiPlus (E : C) : ℝ :=
  if hE : IsZero E then 0 else
    (s.nonempty_hnFiltration E).some.phase ⟨0, (s.nonempty_hnFiltration E).some.n_pos hE⟩

open Classical in
/-- The smallest phase `φ⁻(E)` of `E`: the last phase of any Harder–Narasimhan filtration of `E`
(`TauCeti.Slicing.phiMinus_eq_phase`) when `E` is nonzero, and `0` when `E` is zero. -/
noncomputable def phiMinus (E : C) : ℝ :=
  if hE : IsZero E then 0 else
    (s.nonempty_hnFiltration E).some.phase
      ⟨(s.nonempty_hnFiltration E).some.n - 1, by
        have := (s.nonempty_hnFiltration E).some.n_pos hE; omega⟩

/-- The junk value: `φ⁺` of a zero object is `0`. -/
lemma phiPlus_eq_zero_of_isZero (hE : IsZero E) : s.phiPlus E = 0 := by simp [phiPlus, hE]

/-- The junk value: `φ⁻` of a zero object is `0`. -/
lemma phiMinus_eq_zero_of_isZero (hE : IsZero E) : s.phiMinus E = 0 := by simp [phiMinus, hE]

/-- `φ⁺(E)` is the first phase of any Harder–Narasimhan filtration of `E` with a factor. -/
theorem phiPlus_eq_phase (F : HNFiltration s.P E) (hn : 0 < F.n) :
    s.phiPlus E = F.phase ⟨0, hn⟩ := by
  have hE := s.not_isZero_of_n_pos F hn
  simp only [phiPlus, hE, dite_false]
  exact le_antisymm (s.phase_zero_le_phase_zero F _ hn (HNFiltration.n_pos _ hE))
    (s.phase_zero_le_phase_zero _ F (HNFiltration.n_pos _ hE) hn)

/-- `φ⁻(E)` is the last phase of any Harder–Narasimhan filtration of `E` with a factor. -/
theorem phiMinus_eq_phase (F : HNFiltration s.P E) (hn : 0 < F.n) :
    s.phiMinus E = F.phase ⟨F.n - 1, by omega⟩ := by
  have hE := s.not_isZero_of_n_pos F hn
  simp only [phiMinus, hE, dite_false]
  exact le_antisymm (s.phase_last_le_phase_last _ F (HNFiltration.n_pos _ hE) hn)
    (s.phase_last_le_phase_last F _ hn (HNFiltration.n_pos _ hE))

/-- Isomorphic objects have the same `φ⁺`. -/
theorem phiPlus_congr {E E' : C} (e : E ≅ E') : s.phiPlus E = s.phiPlus E' := by
  by_cases hE : IsZero E
  · rw [s.phiPlus_eq_zero_of_isZero hE, s.phiPlus_eq_zero_of_isZero (hE.of_iso e.symm)]
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  rw [s.phiPlus_eq_phase F (F.n_pos hE), s.phiPlus_eq_phase (F.ofIso e) (F.n_pos hE)]
  -- `rw` cannot use `ofIso_phase` through the index in `Fin (F.ofIso e).n`
  exact (HNFiltration.ofIso_phase _ _ _).symm

/-- Isomorphic objects have the same `φ⁻`. -/
theorem phiMinus_congr {E E' : C} (e : E ≅ E') : s.phiMinus E = s.phiMinus E' := by
  by_cases hE : IsZero E
  · rw [s.phiMinus_eq_zero_of_isZero hE, s.phiMinus_eq_zero_of_isZero (hE.of_iso e.symm)]
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  rw [s.phiMinus_eq_phase F (F.n_pos hE), s.phiMinus_eq_phase (F.ofIso e) (F.n_pos hE)]
  -- `rw` cannot use `ofIso_phase` through the index in `Fin (F.ofIso e).n`
  exact (HNFiltration.ofIso_phase _ _ _).symm

/-- Every phase of a Harder–Narasimhan filtration of `E` lies between `φ⁻(E)` and `φ⁺(E)`. -/
theorem phase_mem_Icc (F : HNFiltration s.P E) (j : Fin F.n) :
    F.phase j ∈ Set.Icc (s.phiMinus E) (s.phiPlus E) := by
  have hn : 0 < F.n := j.pos
  rw [s.phiMinus_eq_phase F hn, s.phiPlus_eq_phase F hn]
  exact ⟨F.phase_strictAnti.antitone (Fin.le_def.2 (show j.val ≤ F.n - 1 by omega)),
    F.phase_strictAnti.antitone (Fin.le_def.2 (Nat.zero_le _))⟩

/-- `φ⁻(E) ≤ φ⁺(E)`, also for zero `E`, where both are `0`. -/
theorem phiMinus_le_phiPlus (E : C) : s.phiMinus E ≤ s.phiPlus E := by
  by_cases hE : IsZero E
  · rw [s.phiMinus_eq_zero_of_isZero hE, s.phiPlus_eq_zero_of_isZero hE]
  · obtain ⟨F⟩ := s.nonempty_hnFiltration E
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

/-- A nonzero object receives a nonzero map from an object of `P (φ⁺(E))`. The proof takes the
first factor of a Harder–Narasimhan filtration
(`TauCeti.Slicing.exists_hom_from_factor_zero_ne_zero`). -/
theorem exists_hom_from_phiPlus_ne_zero (hE : ¬ IsZero E) :
    ∃ (A : C) (f : A ⟶ E), s.P (s.phiPlus E) A ∧ f ≠ 0 := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_ne_zero F (F.n_pos hE)
  exact ⟨_, f, s.phiPlus_eq_phase F (F.n_pos hE) ▸ F.mem_factor _, hf⟩

/-- A nonzero object maps nonzero to an object of `P (φ⁻(E))`. The proof takes the last factor of
a Harder–Narasimhan filtration (`TauCeti.Slicing.exists_hom_to_factor_last_ne_zero`). -/
theorem exists_hom_to_phiMinus_ne_zero (hE : ¬ IsZero E) :
    ∃ (B : C) (f : E ⟶ B), s.P (s.phiMinus E) B ∧ f ≠ 0 := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  obtain ⟨f, hf⟩ := s.exists_hom_to_factor_last_ne_zero F (F.n_pos hE)
  exact ⟨_, f, s.phiMinus_eq_phase F (F.n_pos hE) ▸ F.mem_factor _, hf⟩

/-- A nonzero object of `P φ` has `φ⁺(E) = φ`. -/
theorem phiPlus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiPlus E = φ :=
  s.phiPlus_eq_phase (HNFiltration.single h hE) one_pos

/-- A nonzero object of `P φ` has `φ⁻(E) = φ`. -/
theorem phiMinus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiMinus E = φ :=
  s.phiMinus_eq_phase (HNFiltration.single h hE) one_pos

/-- An object has `φ⁻(E) = φ⁺(E)` exactly when it lies in some slice `P φ`, that is, for nonzero
`E`, when `E` is semistable. For nonzero `E` the phase `φ` is then `φ⁺(E)`, by
`TauCeti.Slicing.phiPlus_eq_of_mem`. -/
theorem phiMinus_eq_phiPlus_iff : s.phiMinus E = s.phiPlus E ↔ ∃ φ, s.P φ E := by
  by_cases hE : IsZero E
  · exact ⟨fun _ ↦ ⟨0, (s.P 0).prop_of_isZero hE⟩,
      fun _ ↦ by rw [s.phiMinus_eq_zero_of_isZero hE, s.phiPlus_eq_zero_of_isZero hE]⟩
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ by rw [s.phiMinus_eq_of_mem hE hφ, s.phiPlus_eq_of_mem hE hφ]⟩
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have hn := F.n_pos hE
  rw [s.phiMinus_eq_phase F hn, s.phiPlus_eq_phase F hn] at h
  have h1 : F.n = 1 := by
    have := congrArg Fin.val (F.phase_strictAnti.injective h)
    simp only at this
    omega
  obtain ⟨e⟩ := F.nonempty_iso_factor_zero hn
  have hlast : (⟨0, hn⟩ : Fin F.n).succ = Fin.last F.n := Fin.ext (by simp; omega)
  exact ⟨_, (s.P _).prop_of_iso
    (e.symm ≪≫ eqToIso (congrArg F.obj hlast) ≪≫ F.isoTop) (F.mem_factor _)⟩

/-- Shifting a nonzero object by `n` adds `n` to `φ⁺`. -/
theorem phiPlus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiPlus (E⟦n⟧) = s.phiPlus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  rw [s.phiPlus_eq_phase (F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2) (F.n_pos hE),
    s.phiPlus_eq_phase F (F.n_pos hE)]
  -- the index `⟨0, _⟩ : Fin (F.shift n _).n` is the index `⟨0, _⟩ : Fin F.n`
  exact HNFiltration.shift_phase _ _ _ _

/-- Shifting a nonzero object by `n` adds `n` to `φ⁻`. -/
theorem phiMinus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiMinus (E⟦n⟧) = s.phiMinus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  rw [s.phiMinus_eq_phase (F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2) (F.n_pos hE),
    s.phiMinus_eq_phase F (F.n_pos hE)]
  -- the index `⟨(F.shift n _).n - 1, _⟩` unfolds to `⟨F.n - 1, _⟩`
  exact HNFiltration.shift_phase _ _ _ _

/-- For a distinguished triangle `A → E → B → A⟦1⟧` with `E` nonzero,
`φ⁺(E) ≤ max (φ⁺(A)) (φ⁺(B))`. -/
theorem phiPlus_le_max (T : Triangle C) (hT : T ∈ distTriang C) (hE : ¬ IsZero T.obj₂) :
    s.phiPlus T.obj₂ ≤ max (s.phiPlus T.obj₁) (s.phiPlus T.obj₃) := by
  by_contra! h
  obtain ⟨A, f, hA, hf⟩ := s.exists_hom_from_phiPlus_ne_zero hE
  obtain ⟨g, rfl⟩ := T.coyoneda_exact₂ hT f
    (s.hom_eq_zero_of_phiPlus_lt hA ((le_max_right _ _).trans_lt h) _)
  exact hf (by rw [s.hom_eq_zero_of_phiPlus_lt hA ((le_max_left _ _).trans_lt h) g, zero_comp])

/-- For a distinguished triangle `A → E → B → A⟦1⟧` with `E` nonzero,
`min (φ⁻(A)) (φ⁻(B)) ≤ φ⁻(E)`. -/
theorem min_le_phiMinus (T : Triangle C) (hT : T ∈ distTriang C) (hE : ¬ IsZero T.obj₂) :
    min (s.phiMinus T.obj₁) (s.phiMinus T.obj₃) ≤ s.phiMinus T.obj₂ := by
  by_contra! h
  obtain ⟨B, f, hB, hf⟩ := s.exists_hom_to_phiMinus_ne_zero hE
  obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT f
    (s.hom_eq_zero_of_lt_phiMinus hB (h.trans_le (min_le_left _ _)) _)
  exact hf (by rw [s.hom_eq_zero_of_lt_phiMinus hB (h.trans_le (min_le_right _ _)) g, comp_zero])

end Slicing

end TauCeti
