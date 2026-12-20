/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType
import TauCeti.GroupTheory.Coxeter.Matrix

/-!
# Finite Coxeter types

Valid names in `TauCeti.FiniteCoxeterType` index the connected diagrams in Davis,
*The Geometry and Topology of Coxeter Groups*, Table 6.1, omitting low-rank coincidences.
For valid `I m` the parameter is the edge label, two more than Mathlib's parameter.

`TauCeti.DynkinType.toFiniteCoxeterType` forgets the orientation of multiple edges.
It preserves the entries of `TauCeti.DynkinType.coxeterMatrix`, including the native
numbering of D with short arms at nodes 0 and 1 in ranks at least four.
Both B and C map to B, and G₂ maps to I 6. The valid types outside the image
of valid Dynkin types are H₃, H₄ and the valid dihedral types other than I 6.
A valid Coxeter type with all entries at most three comes from a valid simply laced
Dynkin type.
-/

public section

namespace TauCeti

/-- Names for irreducible finite Coxeter systems, with parameter bounds given by
`FiniteCoxeterType.Valid`. -/
inductive FiniteCoxeterType where
  | A (n : ℕ) | B (n : ℕ) | D (n : ℕ)
  | E6 | E7 | E8 | F4 | H3 | H4
  /-- The dihedral type with edge label `m`, valid for `5 ≤ m`.
  Its matrix is `CoxeterMatrix.I (m - 2)`. -/
  | I (m : ℕ)
  deriving DecidableEq

namespace FiniteCoxeterType

/-- The number of generators. Exposed so the index of a standard matrix reduces to `Fin n`. -/
@[expose] def rank : FiniteCoxeterType → ℕ
  | A n | B n => n
  | D n => (DynkinType.D n).rank
  | E6 => 6 | E7 => 7 | E8 => 8
  | F4 => 4 | H3 => 3 | H4 => 4
  | I _ => 2

@[simp] lemma rank_A (n : ℕ) : (A n).rank = n := rfl
@[simp] lemma rank_B (n : ℕ) : (B n).rank = n := rfl
@[simp] lemma rank_D (n : ℕ) : (D n).rank = n := rfl
@[simp] lemma rank_E6 : E6.rank = 6 := rfl
@[simp] lemma rank_E7 : E7.rank = 7 := rfl
@[simp] lemma rank_E8 : E8.rank = 8 := rfl
@[simp] lemma rank_F4 : F4.rank = 4 := rfl
@[simp] lemma rank_H3 : H3.rank = 3 := rfl
@[simp] lemma rank_H4 : H4.rank = 4 := rfl
@[simp] lemma rank_I (m : ℕ) : (I m).rank = 2 := rfl

/-- Parameter ranges for distinct irreducible types. In rank two, labels 3 and 4
are represented by `A 2` and `B 2`. -/
def Valid : FiniteCoxeterType → Prop
  | A n => 1 ≤ n
  | B n => 2 ≤ n
  | D n => 4 ≤ n
  | I m => 5 ≤ m
  | _ => True

instance instDecidablePredValid : DecidablePred Valid
  | A n => inferInstanceAs (Decidable (1 ≤ n))
  | B n => inferInstanceAs (Decidable (2 ≤ n))
  | D n => inferInstanceAs (Decidable (4 ≤ n))
  | I m => inferInstanceAs (Decidable (5 ≤ m))
  | E6 | E7 | E8 | F4 | H3 | H4 => inferInstanceAs (Decidable True)

@[simp] lemma valid_A {n : ℕ} : (A n).Valid ↔ 1 ≤ n := Iff.rfl
@[simp] lemma valid_B {n : ℕ} : (B n).Valid ↔ 2 ≤ n := Iff.rfl
@[simp] lemma valid_D {n : ℕ} : (D n).Valid ↔ 4 ≤ n := Iff.rfl
@[simp] lemma valid_E6 : E6.Valid := trivial
@[simp] lemma valid_E7 : E7.Valid := trivial
@[simp] lemma valid_E8 : E8.Valid := trivial
@[simp] lemma valid_F4 : F4.Valid := trivial
@[simp] lemma valid_H3 : H3.Valid := trivial
@[simp] lemma valid_H4 : H4.Valid := trivial
@[simp] lemma valid_I {m : ℕ} : (I m).Valid ↔ 5 ≤ m := Iff.rfl

/-- Every valid type has at least one generator. -/
lemma rank_pos {t : FiniteCoxeterType} (ht : t.Valid) : 0 < t.rank := by
  cases t <;> simp_all <;> omega

/-- The standard matrix in Mathlib's numbering except for D, where the native
Dynkin numbering places the fork at 2 for ranks at least four. For `I m`,
Mathlib's parameter is `m - 2`, with subtraction truncated at zero. -/
def coxeterMatrix : (t : FiniteCoxeterType) → CoxeterMatrix (Fin t.rank)
  | A n => CoxeterMatrix.A n
  | B n => CoxeterMatrix.B n
  | D n => (DynkinType.D n).coxeterMatrix
  | E6 => CoxeterMatrix.E₆
  | E7 => CoxeterMatrix.E₇
  | E8 => CoxeterMatrix.E₈
  | F4 => CoxeterMatrix.F₄
  | H3 => CoxeterMatrix.H₃
  | H4 => CoxeterMatrix.H₄
  | I m => CoxeterMatrix.I (m - 2)

@[simp] lemma coxeterMatrix_A (n : ℕ) : (A n).coxeterMatrix = CoxeterMatrix.A n := (rfl)
@[simp] lemma coxeterMatrix_B (n : ℕ) : (B n).coxeterMatrix = CoxeterMatrix.B n := (rfl)
@[simp] lemma coxeterMatrix_D (n : ℕ) :
    (D n).coxeterMatrix = (DynkinType.D n).coxeterMatrix := (rfl)
@[simp] lemma coxeterMatrix_E6 : E6.coxeterMatrix = CoxeterMatrix.E₆ := (rfl)
@[simp] lemma coxeterMatrix_E7 : E7.coxeterMatrix = CoxeterMatrix.E₇ := (rfl)
@[simp] lemma coxeterMatrix_E8 : E8.coxeterMatrix = CoxeterMatrix.E₈ := (rfl)
@[simp] lemma coxeterMatrix_F4 : F4.coxeterMatrix = CoxeterMatrix.F₄ := (rfl)
@[simp] lemma coxeterMatrix_H3 : H3.coxeterMatrix = CoxeterMatrix.H₃ := (rfl)
@[simp] lemma coxeterMatrix_H4 : H4.coxeterMatrix = CoxeterMatrix.H₄ := (rfl)
@[simp] lemma coxeterMatrix_I (m : ℕ) : (I m).coxeterMatrix = CoxeterMatrix.I (m - 2) := (rfl)

/-- The dihedral parameter is the off-diagonal entry starting at label two. -/
theorem coxeterMatrix_I_apply_of_ne {m : ℕ} (hm : 2 ≤ m) {i j : Fin 2} (hij : i ≠ j) :
    (I m).coxeterMatrix i j = m := by
  rw [coxeterMatrix_I, CoxeterMatrix.I_apply_of_ne _ hij, Nat.sub_add_cancel hm]

-- Native D₄ has centre 2. In Bourbaki order the centre is 1.
example : (D 4).coxeterMatrix (2 : Fin 4) (3 : Fin 4) = 3 ∧
    (D 4).coxeterMatrix (1 : Fin 4) (3 : Fin 4) = 2 := by
  norm_num [DynkinType.coxeterMatrix_D (n := 4) (by decide), CoxeterMatrix.reindex_apply,
    CoxeterMatrix.D, Fin.revPerm]

example : (I 5).coxeterMatrix = CoxeterMatrix.I 3 := by simp

example : ¬ (B 1).Valid ∧ ¬ (I 3).Valid ∧ ¬ (I 4).Valid := by simp

end FiniteCoxeterType

namespace DynkinType

/-- The Coxeter type obtained by forgetting the orientation of the Dynkin diagram. -/
def toFiniteCoxeterType : DynkinType → FiniteCoxeterType
  | A n => .A n
  | B n | C n => .B n
  | D n => .D n
  | E6 => .E6
  | E7 => .E7
  | E8 => .E8
  | F4 => .F4
  | G2 => .I 6

@[simp] lemma toFiniteCoxeterType_A (n : ℕ) : (A n).toFiniteCoxeterType = .A n := (rfl)
@[simp] lemma toFiniteCoxeterType_B (n : ℕ) : (B n).toFiniteCoxeterType = .B n := (rfl)
@[simp] lemma toFiniteCoxeterType_C (n : ℕ) : (C n).toFiniteCoxeterType = .B n := (rfl)
@[simp] lemma toFiniteCoxeterType_D (n : ℕ) : (D n).toFiniteCoxeterType = .D n := (rfl)
@[simp] lemma toFiniteCoxeterType_E6 : E6.toFiniteCoxeterType = .E6 := (rfl)
@[simp] lemma toFiniteCoxeterType_E7 : E7.toFiniteCoxeterType = .E7 := (rfl)
@[simp] lemma toFiniteCoxeterType_E8 : E8.toFiniteCoxeterType = .E8 := (rfl)
@[simp] lemma toFiniteCoxeterType_F4 : F4.toFiniteCoxeterType = .F4 := (rfl)
@[simp] lemma toFiniteCoxeterType_G2 : G2.toFiniteCoxeterType = .I 6 := (rfl)

/-- Forgetting edge orientations preserves rank. -/
@[simp] theorem rank_toFiniteCoxeterType (t : DynkinType) :
    t.toFiniteCoxeterType.rank = t.rank := by cases t <;> simp

/-- Every valid Dynkin type gives a valid Coxeter type. -/
theorem Valid.toFiniteCoxeterType {t : DynkinType} (ht : t.Valid) :
    t.toFiniteCoxeterType.Valid := by
  cases t with
  | C n => simpa using le_trans (by decide : 2 ≤ 3) (valid_C.mp ht)
  | _ => simp_all

-- Match the rank casts before simp reduces the Dynkin constructor.
/-- The Coxeter entries agree under the rank identification. -/
@[simp↓] theorem coxeterMatrix_toFiniteCoxeterType_apply (t : DynkinType) (i j : Fin t.rank) :
    t.toFiniteCoxeterType.coxeterMatrix (Fin.cast t.rank_toFiniteCoxeterType.symm i)
      (Fin.cast t.rank_toFiniteCoxeterType.symm j) = t.coxeterMatrix i j := by
  -- After splitting the type, both ranks reduce to the same number and Fin.cast is identity.
  cases t <;> simp only [toFiniteCoxeterType, FiniteCoxeterType.coxeterMatrix,
    coxeterMatrix_A, coxeterMatrix_B, coxeterMatrix_C, coxeterMatrix_E6, coxeterMatrix_E7,
    coxeterMatrix_E8, coxeterMatrix_F4, coxeterMatrix_G2, CoxeterMatrix.G₂_eq_I] <;> rfl

end DynkinType

namespace FiniteCoxeterType

/-- Among valid types, only H and the dihedral types with label other than six
lie outside the image of valid Dynkin types. -/
theorem exists_valid_toFiniteCoxeterType_eq_iff {t : FiniteCoxeterType} (ht : t.Valid) :
    (∃ d : DynkinType, d.Valid ∧ d.toFiniteCoxeterType = t) ↔
      t ≠ H3 ∧ t ≠ H4 ∧ t ≠ I 5 ∧ ∀ m ≥ 7, t ≠ I m := by
  constructor
  · rintro ⟨d, _, rfl⟩
    cases d with
    | G2 => simp; omega
    | _ => simp
  · intro h
    cases t with
    | A n => exact ⟨.A n, by simpa using ht, by simp⟩
    | B n => exact ⟨.B n, by simpa using ht, by simp⟩
    | D n => exact ⟨.D n, by simpa using ht, by simp⟩
    | E6 => exact ⟨.E6, by simp, by simp⟩
    | E7 => exact ⟨.E7, by simp, by simp⟩
    | E8 => exact ⟨.E8, by simp, by simp⟩
    | F4 => exact ⟨.F4, by simp, by simp⟩
    | H3 => exact (h.1 rfl).elim
    | H4 => exact (h.2.1 rfl).elim
    | I m =>
      have hm : m = 6 := by
        have h₅ := valid_I.mp ht
        have hne : m ≠ 5 := fun he ↦ h.2.2.1 (congrArg I he)
        have hlt : ¬7 ≤ m := fun h₇ ↦ h.2.2.2 m h₇ rfl
        omega
      subst m
      exact ⟨.G2, by simp, by simp⟩

/-- A valid finite Coxeter type with all labels at most three comes from a valid
simply laced Dynkin type by forgetting edge orientations. -/
theorem exists_valid_isSimplyLaced_toFiniteCoxeterType_eq_of_le_three
    {t : FiniteCoxeterType} (ht : t.Valid)
    (h : ∀ i j, t.coxeterMatrix i j ≤ 3) :
    ∃ d : DynkinType, d.Valid ∧ d.IsSimplyLaced ∧ d.toFiniteCoxeterType = t := by
  cases t with
  | A n => exact ⟨.A n, by simpa using ht, by simp⟩
  | D n => exact ⟨.D n, by simpa using ht, by simp⟩
  | E6 => exact ⟨.E6, by simp⟩
  | E7 => exact ⟨.E7, by simp⟩
  | E8 => exact ⟨.E8, by simp⟩
  | B n =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (valid_B.mp ht)
    rw [coxeterMatrix_B] at h
    have h' := h (Fin.natAdd k (0 : Fin 2)) (Fin.natAdd k (1 : Fin 2))
    rw [CoxeterMatrix.B_natAdd] at h'
    exact absurd h' (by decide)
  | F4 => exact absurd (h (1 : Fin 4) (2 : Fin 4)) (by rw [coxeterMatrix_F4]; decide)
  | H3 => exact absurd (h (1 : Fin 3) (2 : Fin 3)) (by rw [coxeterMatrix_H3]; decide)
  | H4 => exact absurd (h (2 : Fin 4) (3 : Fin 4)) (by rw [coxeterMatrix_H4]; decide)
  | I m =>
    have hm := valid_I.mp ht
    have h' := h (0 : Fin 2) (1 : Fin 2)
    rw [coxeterMatrix_I_apply_of_ne (by omega) (by decide)] at h'
    omega

end FiniteCoxeterType

end TauCeti
