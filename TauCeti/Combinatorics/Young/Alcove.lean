/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Initial

/-!
# Admissible Young paths in a Hecke alcove

The `(k, l)` Young alcove consists of diagrams with at most `k` rows and first-to-last
row difference at most `l - k`. An admissible standard tableau records a path that stays
in this alcove at every stage, including its endpoint. An admissible endpoint alone does
not make every tableau admissible.

For `0 < k < l`, every alcove diagram has an admissible path: read its columns in order.
During the full-height columns a prefix has row difference at most one; afterwards its
last row already has its final length. This gives occurrence of every reduced alcove
label as well, without using generic Hecke projectors at a root of unity.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 3, for the admissible Young paths.
-/

public section

namespace YoungDiagram

/-- Membership in the `(k, l)` Young alcove for the root-of-unity Hecke path model.
Rows are numbered from zero, so the last of the `k` rows has index `k - 1`. -/
def IsHeckeAdmissible (μ : YoungDiagram) (k l : ℕ) : Prop :=
  μ.colLen 0 ≤ k ∧ μ.rowLen 0 ≤ μ.rowLen (k - 1) + (l - k)

/-- The height and width conditions defining the Young alcove. -/
theorem isHeckeAdmissible_iff (μ : YoungDiagram) (k l : ℕ) :
    μ.IsHeckeAdmissible k l ↔
      μ.colLen 0 ≤ k ∧ μ.rowLen 0 ≤ μ.rowLen (k - 1) + (l - k) :=
  (Iff.rfl)

/-- The empty diagram belongs to every Young alcove. -/
@[simp]
theorem isHeckeAdmissible_bot (k l : ℕ) : (⊥ : YoungDiagram).IsHeckeAdmissible k l := by
  simp [isHeckeAdmissible_iff]

/-- Adding the same number of full-height columns to two diagrams preserves their alcove
condition. The height bounds refer to the number of rows, rather than to the size. -/
theorem isHeckeAdmissible_iff_of_rowLen_eq_add {μ ν : YoungDiagram} {k l d : ℕ}
    (hμ : μ.colLen 0 ≤ k) (hν : ν.colLen 0 ≤ k)
    (h : ∀ i < k, ν.rowLen i = μ.rowLen i + d) :
    ν.IsHeckeAdmissible k l ↔ μ.IsHeckeAdmissible k l := by
  by_cases hk : k = 0
  · subst k
    simp [isHeckeAdmissible_iff, hμ, hν]
  rw [isHeckeAdmissible_iff, isHeckeAdmissible_iff, and_iff_right hν, and_iff_right hμ,
    h 0 (by omega), h (k - 1) (by omega)]
  omega

end YoungDiagram

namespace TauCeti.StandardYoungTableau

variable {μ : YoungDiagram} {k l : ℕ}

/-- A standard tableau is an admissible Hecke path when its endpoint and every strict
initial diagram belong to the `(k, l)` Young alcove. -/
def IsHeckeAdmissible (T : StandardYoungTableau μ) (k l : ℕ) : Prop :=
  μ.IsHeckeAdmissible k l ∧ ∀ i : Fin μ.card, (T.initialDiagram i).IsHeckeAdmissible k l

/-- Admissibility tests all initial shapes as well as the endpoint. -/
theorem isHeckeAdmissible_iff (T : StandardYoungTableau μ) (k l : ℕ) :
    T.IsHeckeAdmissible k l ↔
      μ.IsHeckeAdmissible k l ∧ ∀ i : Fin μ.card, (T.initialDiagram i).IsHeckeAdmissible k l :=
  (Iff.rfl)

/-- A column-reading prefix of an alcove diagram remains in the alcove, including while
an initial full-height column is only partly filled. -/
theorem isHeckeAdmissible_initialDiagram_colSuperstandard
    (hk : 0 < k) (hkl : k < l) (hμ : μ.IsHeckeAdmissible k l) (i : Fin μ.card) :
    ((colSuperstandard μ).initialDiagram i).IsHeckeAdmissible k l := by
  obtain ⟨b, rfl⟩ := (colSuperstandard μ).surjective i
  obtain ⟨hheight, hwidth⟩ := (YoungDiagram.isHeckeAdmissible_iff μ k l).mp hμ
  have hle := (colSuperstandard μ).initialDiagram_le (colSuperstandard μ b)
  refine (YoungDiagram.isHeckeAdmissible_iff _ k l).mpr
    ⟨(YoungDiagram.colLen_le_of_le hle 0).trans hheight, ?_⟩
  have hrow : b.val.1 < k :=
    (YoungDiagram.lt_colLen_zero_of_mem b.property).trans_le hheight
  have hbottom : ¬ k - 1 < b.val.1 := by omega
  rw [rowLen_initialDiagram_colSuperstandard b 0,
    rowLen_initialDiagram_colSuperstandard b (k - 1), ite_eq_right hbottom, add_zero]
  by_cases hc : b.val.2 < μ.rowLen (k - 1)
  · rw [min_eq_right hc.le]
    have hmin := min_le_right (μ.rowLen 0) b.val.2
    split_ifs <;> omega
  · rw [min_eq_left (by omega : μ.rowLen (k - 1) ≤ b.val.2)]
    have hfirst := YoungDiagram.rowLen_le_of_le hle 0
    rw [rowLen_initialDiagram_colSuperstandard b 0] at hfirst
    exact hfirst.trans hwidth

/-- The column-reading path is admissible exactly when its endpoint lies in the alcove. -/
@[simp]
theorem isHeckeAdmissible_colSuperstandard_iff (hk : 0 < k) (hkl : k < l) :
    (colSuperstandard μ).IsHeckeAdmissible k l ↔ μ.IsHeckeAdmissible k l :=
  ⟨fun hT => hT.1,
    fun hμ => ⟨hμ, isHeckeAdmissible_initialDiagram_colSuperstandard hk hkl hμ⟩⟩

/-- A Young diagram occurs as the endpoint of an alcove path exactly when it satisfies
the alcove inequalities. In particular every reduced admissible label occurs at its size. -/
theorem exists_isHeckeAdmissible_iff (hk : 0 < k) (hkl : k < l) :
    (∃ T : StandardYoungTableau μ, T.IsHeckeAdmissible k l) ↔ μ.IsHeckeAdmissible k l :=
  ⟨fun ⟨_, hT⟩ => hT.1,
    fun hμ => ⟨colSuperstandard μ, (isHeckeAdmissible_colSuperstandard_iff hk hkl).mpr hμ⟩⟩

end TauCeti.StandardYoungTableau
