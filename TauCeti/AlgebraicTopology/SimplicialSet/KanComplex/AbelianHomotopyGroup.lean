/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.IntervalCases
import TauCeti.AlgebraicTopology.SimplicialSet.Horn

/-!
# Higher homotopy groups of Kan complexes are abelian

For a Kan complex `X` with a vertex `x`, the homotopy group `SSet.KanComplex.π (n + 2) X x` is
commutative (`SSet.KanComplex.π.commGroup`).

The group structure on `π (n + 1) X x` is defined by Mathlib's `SSet.PtSimplex.MulStruct` in the
last direction: `mk p * mk q = mk r` when `q`, `r` and `p` are the faces `n`, `n + 1` and `n + 2`
of an `(n + 2)`-simplex whose other faces are constant. A `MulStruct p q r j` in another direction
`j` asks for the same with the faces `j`, `j + 1` and `j + 2`. In degree at least two there are
two consecutive directions, and they compare as follows.

* `SSet.PtSimplex.MulStruct.ofSucc`: a product in the direction `i.succ` is a product in the
  direction `i.castSucc`, with the same factors in the same order.
* `SSet.PtSimplex.MulStruct.swapSucc`: a product in the direction `i.castSucc` is a product in
  the direction `i.succ` with the two factors exchanged.

Together they show that the product does not depend on the order of the factors, in every
direction (`SSet.PtSimplex.MulStruct.swap`). Each comparison fills one horn `Λ[n + 4, k]` whose
nonconstant faces lie in the five consecutive positions `i, …, i + 4`; the faces of these faces are
listed by a table indexed by pairs of positions, which makes the family compatible
(`SSet.horn.IsCompatible.of_δ_eq`) and computes the remaining face of the filler
(`SSet.δ_comp_δ_comp_eq_of_forall_ne`). The first comparison uses, as one of its faces, an
`(n + 3)`-simplex whose faces at the positions `i, …, i + 3` are `q, q, p, p`, obtained by filling a
horn whose other faces are degenerate.

## References

* J. P. May, *Simplicial Objects in Algebraic Topology*, University of Chicago Press, 1967,
  Chapter I, §4.
* J. Lurie, *Kerodon*, §3.2.3.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

variable {X : SSet.{u}}

namespace PtSimplex.MulStruct

variable {x : X _⦋0⦌} {n : ℕ}

/-- The sequence `a, b, c, d, d, …` of morphisms, used to list the four faces of a simplex at the
positions `i, …, i + 3`. -/
private def faces4 {m : ℕ} (a b c d : Δ[m] ⟶ X) : ℕ → (Δ[m] ⟶ X)
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- The family of faces of an `(m + 1)`-simplex which is `f t` at the position `i + t` for
`t < 4`, and constant at `x` elsewhere. -/
private def windowFaces {m : ℕ} (x : X _⦋0⦌) (f : ℕ → (Δ[m] ⟶ X)) (i : ℕ) (l : Fin (m + 2)) :
    Δ[m] ⟶ X :=
  if i ≤ l.val ∧ l.val < i + 4 then f (l.val - i) else const x

/-- `windowFaces x f i` only depends on the first four values of `f`. -/
private lemma windowFaces_congr {m : ℕ} {f g : ℕ → (Δ[m] ⟶ X)} (h : ∀ t < 4, f t = g t) (i : ℕ)
    (l : Fin (m + 2)) : windowFaces x f i l = windowFaces x g i l := by
  unfold windowFaces
  split_ifs with hl
  · exact h _ (by omega)
  · rfl

/-- The value of `windowFaces x f i` at the position `i + t`, for `t < 4`. -/
private lemma windowFaces_eq {m : ℕ} {f : ℕ → (Δ[m] ⟶ X)} {i : ℕ} {l : Fin (m + 2)} (t : ℕ)
    (ht : t < 4) (hl : l.val = i + t) : windowFaces x f i l = f t := by
  unfold windowFaces
  rw [ite_eq_left (by omega), show l.val - i = t by omega]

/-- The symmetric function of pairs of vertices of `Δ[m + 2]` which is `T s t` on the pair
`i + s < i + t` for `t < 5`, and constant at `x` on the other pairs. It lists the faces of
codimension two of an `(m + 2)`-simplex whose nonconstant faces are at the positions
`i, …, i + 4`. -/
private def windowTable {m : ℕ} (x : X _⦋0⦌) (T : ℕ → ℕ → (Δ[m] ⟶ X)) (i : ℕ) (a b : Fin (m + 3)) :
    Δ[m] ⟶ X :=
  if i ≤ a.val ∧ a.val < i + 5 ∧ i ≤ b.val ∧ b.val < i + 5 then
    if a.val ≤ b.val then T (a.val - i) (b.val - i) else T (b.val - i) (a.val - i)
  else const x

/-- `windowTable x T i` is symmetric. -/
private lemma windowTable_symm {m : ℕ} (T : ℕ → ℕ → (Δ[m] ⟶ X)) (i : ℕ) (a b : Fin (m + 3)) :
    windowTable x T i a b = windowTable x T i b a := by
  obtain rfl | hab := eq_or_ne a b
  · rfl
  have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  unfold windowTable
  split_ifs <;> first | rfl | omega

/-- The faces of the face `s` of a simplex whose faces of codimension two are listed by `T`, as in
`windowTable`: the face `t` of the face `s` omits the vertices `s` and `s.succAbove t`. -/
private def tableRow {m : ℕ} (T : ℕ → ℕ → (Δ[m] ⟶ X)) (s t : ℕ) : Δ[m] ⟶ X :=
  if t < s then T t s else T s (t + 1)

/-- The faces of codimension two listed by `windowTable x T i` around the vertex `i + s` are the
faces `windowFaces x (tableRow T s) i` of the face at the position `i + s`. -/
private lemma windowTable_succAbove {m : ℕ} (T : ℕ → ℕ → (Δ[m] ⟶ X)) (i s : ℕ) (j : Fin (m + 3))
    (hj : j.val = i + s) (hs : s < 5) (l : Fin (m + 2)) :
    windowTable x T i j (j.succAbove l) = windowFaces x (tableRow T s) i l := by
  rcases lt_or_ge l.castSucc j with h | h
  · have e : (j.succAbove l).val = l.val := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
    have h' : l.val < j.val := by simpa [Fin.lt_def] using h
    unfold windowTable windowFaces tableRow
    simp only [e, hj, Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  · have e : (j.succAbove l).val = l.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
    have h' : j.val ≤ l.val := by simpa [Fin.le_def] using h
    unfold windowTable windowFaces tableRow
    simp only [e, hj, Nat.add_sub_cancel_left, show l.val + 1 - i = l.val - i + 1 by omega]
    split_ifs <;> first | rfl | omega

section

variable {p q r : X.PtSimplex (n + 2) x} {i : Fin (n + 1)}

/-- The faces of a `MulStruct` in the direction `i.castSucc`. -/
private lemma δ_map_castSucc (h : MulStruct p q r i.castSucc) (l : Fin (n + 4)) :
    stdSimplex.δ l ≫ h.map = windowFaces x (faces4 q.map r.map p.map (const x)) i.val l := by
  unfold windowFaces
  split_ifs with hl
  · obtain hl | hl | hl | hl : l.val = i.val ∨ l.val = i.val + 1 ∨ l.val = i.val + 2 ∨
        l.val = i.val + 3 := by omega
    · rw [show l.val - i.val = 0 by omega]
      obtain rfl : l = i.castSucc.castSucc.castSucc := Fin.ext (by simpa using hl)
      exact h.δ_castSucc_castSucc_map
    · rw [show l.val - i.val = 1 by omega]
      obtain rfl : l = i.castSucc.castSucc.succ := Fin.ext (by simpa using hl)
      exact h.δ_succ_castSucc_map
    · rw [show l.val - i.val = 2 by omega]
      obtain rfl : l = i.castSucc.succ.succ := Fin.ext (by simpa using hl)
      exact h.δ_succ_succ_map
    · rw [show l.val - i.val = 3 by omega]
      exact h.δ_map_of_gt l (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)
  · rcases not_and_or.1 hl with hl | hl
    · exact h.δ_map_of_lt l (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)
    · exact h.δ_map_of_gt l (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)

/-- The faces of a `MulStruct` in the direction `i.succ`. -/
private lemma δ_map_succ (h : MulStruct p q r i.succ) (l : Fin (n + 4)) :
    stdSimplex.δ l ≫ h.map = windowFaces x (faces4 (const x) q.map r.map p.map) i.val l := by
  unfold windowFaces
  split_ifs with hl
  · obtain hl | hl | hl | hl : l.val = i.val ∨ l.val = i.val + 1 ∨ l.val = i.val + 2 ∨
        l.val = i.val + 3 := by omega
    · rw [show l.val - i.val = 0 by omega]
      exact h.δ_map_of_lt l (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)
    · rw [show l.val - i.val = 1 by omega]
      obtain rfl : l = i.succ.castSucc.castSucc := Fin.ext (by simpa using hl)
      exact h.δ_castSucc_castSucc_map
    · rw [show l.val - i.val = 2 by omega]
      obtain rfl : l = i.succ.castSucc.succ := Fin.ext (by simpa using hl)
      exact h.δ_succ_castSucc_map
    · rw [show l.val - i.val = 3 by omega]
      obtain rfl : l = i.succ.succ.succ := Fin.ext (by simpa using hl)
      exact h.δ_succ_succ_map
  · rcases not_and_or.1 hl with hl | hl
    · exact h.δ_map_of_lt l (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)
    · exact h.δ_map_of_gt l (by simp only [Fin.lt_def, Fin.val_succ]; omega)

/-- A simplex with the faces of a `MulStruct p q r i.castSucc` is one. -/
private def ofWindowFacesCastSucc (σ : Δ[n + 3] ⟶ X)
    (hσ : ∀ l, stdSimplex.δ l ≫ σ = windowFaces x (faces4 q.map r.map p.map (const x)) i.val l) :
    MulStruct p q r i.castSucc where
  map := σ
  δ_castSucc_castSucc_map := by
    rw [hσ, windowFaces_eq 0 (by norm_num) (by simp only [Fin.val_castSucc]; omega)]; rfl
  δ_succ_castSucc_map := by
    rw [hσ, windowFaces_eq 1 (by norm_num) (by simp only [Fin.val_succ, Fin.val_castSucc])]; rfl
  δ_succ_succ_map := by
    rw [hσ, windowFaces_eq 2 (by norm_num) (by simp only [Fin.val_succ, Fin.val_castSucc])]; rfl
  δ_map_of_lt j hj := by
    simp only [Fin.lt_def, Fin.val_castSucc] at hj
    rw [hσ, windowFaces, ite_eq_right_iff]
    omega
  δ_map_of_gt j hj := by
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hj
    rw [hσ, windowFaces]
    split_ifs with h
    · rw [show j.val - i.val = 3 by omega]
      rfl
    · rfl

/-- A simplex with the faces of a `MulStruct p q r i.succ` is one. -/
private def ofWindowFacesSucc (σ : Δ[n + 3] ⟶ X)
    (hσ : ∀ l, stdSimplex.δ l ≫ σ = windowFaces x (faces4 (const x) q.map r.map p.map) i.val l) :
    MulStruct p q r i.succ where
  map := σ
  δ_castSucc_castSucc_map := by
    rw [hσ, windowFaces_eq 1 (by norm_num) (by simp only [Fin.val_succ, Fin.val_castSucc])]; rfl
  δ_succ_castSucc_map := by
    rw [hσ, windowFaces_eq 2 (by norm_num) (by simp only [Fin.val_succ, Fin.val_castSucc])]; rfl
  δ_succ_succ_map := by
    rw [hσ, windowFaces_eq 3 (by norm_num) (by simp only [Fin.val_succ])]; rfl
  δ_map_of_lt j hj := by
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hj
    rw [hσ, windowFaces]
    split_ifs with h
    · rw [show j.val - i.val = 0 by omega]
      rfl
    · rfl
  δ_map_of_gt j hj := by
    simp only [Fin.lt_def, Fin.val_succ] at hj
    rw [hσ, windowFaces, ite_eq_right_iff]
    omega

end

/-- Let `T` list faces of codimension two as in `windowTable`, and let `β s` for `s < 5`, `s ≠ k`
be `(n + 3)`-simplices with the faces `windowFaces x (tableRow T s) i`. Placed at the positions
`i + s` of `Δ[n + 4]`, and with constant faces elsewhere, they fill a horn `Λ[n + 4, i + k]`, and
the remaining face of a filler has the faces `windowFaces x (tableRow T k) i`. -/
private lemma exists_window_filler [KanComplex X] (i : Fin (n + 1)) (T : ℕ → ℕ → (Δ[n + 2] ⟶ X))
    (k : ℕ) (hk : k < 5) (β : ℕ → (Δ[n + 3] ⟶ X))
    (hβ : ∀ s < 5, s ≠ k → ∀ l, stdSimplex.δ l ≫ β s = windowFaces x (tableRow T s) i.val l) :
    ∃ σ : Δ[n + 3] ⟶ X, ∀ l, stdSimplex.δ l ≫ σ = windowFaces x (tableRow T k) i.val l := by
  let K : Fin (n + 5) := ⟨i.val + k, by omega⟩
  let α : ∀ j : Fin (n + 5), j ≠ K → (Δ[n + 3] ⟶ X) := fun j _ ↦
    if i.val ≤ j.val ∧ j.val < i.val + 5 then β (j.val - i.val) else const x
  have hα (j : Fin (n + 5)) (hj : j ≠ K) (l : Fin (n + 4)) :
      stdSimplex.δ l ≫ α j hj = windowTable x T i.val j (j.succAbove l) := by
    by_cases hw : i.val ≤ j.val ∧ j.val < i.val + 5
    · simp only [α, ite_eq_left hw]
      rw [hβ _ (by omega) (fun h ↦ hj (Fin.ext (by simp only [K]; omega))),
        windowTable_succAbove T i.val (j.val - i.val) j (by omega) (by omega)]
    · simp only [α, ite_eq_right hw, comp_const, windowTable]
      rw [ite_eq_right (by omega)]
  have hc := horn.IsCompatible.of_δ_eq _ (windowTable_symm T i.val) hα
  refine ⟨stdSimplex.δ K ≫ hc.liftOfKanComplex, fun l ↦ ?_⟩
  rw [δ_comp_δ_comp_eq_of_forall_ne _ _ (windowTable_symm T i.val) K
    (fun j hj l ↦ by rw [hc.δ_liftOfKanComplex j hj, hα _ hj]) l,
    windowTable_succAbove T i.val k K rfl hk]

section

variable [KanComplex X]

/-- An `(n + 3)`-simplex whose faces at the positions `i, …, i + 3` are `A, A, B, B` and whose
other faces are constant. -/
private lemma exists_windowFaces_aabb (A B : X.PtSimplex (n + 2) x) (i : Fin (n + 1)) :
    ∃ σ : Δ[n + 3] ⟶ X,
      ∀ l, stdSimplex.δ l ≫ σ = windowFaces x (faces4 A.map A.map B.map B.map) i.val l := by
  obtain ⟨σ, hσ⟩ := exists_window_filler (x := x) i
    (fun s t ↦ match s, t with
      | 0, 1 | 0, 2 | 1, 2 => A.map
      | 2, 3 | 2, 4 | 3, 4 => B.map
      | _, _ => const x) 2 (by norm_num)
    (fun s ↦ match s with
      | 0 | 1 => (oneMul A i.castSucc).map
      | _ => (mulOne B i.succ).map)
    (fun s hs hsk l ↦ by
      interval_cases s
      · exact (δ_map_castSucc (oneMul A i.castSucc) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact (δ_map_castSucc (oneMul A i.castSucc) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact absurd rfl hsk
      · exact (δ_map_succ (mulOne B i.succ) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact (δ_map_succ (mulOne B i.succ) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _))
  exact ⟨σ, fun l ↦ (hσ l).trans (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)⟩

variable {p q r : X.PtSimplex (n + 2) x} {i : Fin (n + 1)}

/-- A product of pointed simplices in the direction `i.succ` is a product in the direction
`i.castSucc`, with the same factors in the same order. -/
noncomputable def ofSucc (h : MulStruct p q r i.succ) : MulStruct p q r i.castSucc :=
  have hS := exists_windowFaces_aabb q p i
  have hσ := exists_window_filler (x := x) i
    (fun s t ↦ match s, t with
      | 0, 2 | 0, 3 | 1, 2 => q.map
      | 1, 3 => r.map
      | 1, 4 | 2, 3 | 2, 4 => p.map
      | _, _ => const x) 3 (by norm_num)
    (fun s ↦ match s with
      | 0 => (oneMul q i.succ).map
      | 1 => h.map
      | 2 => hS.choose
      | _ => (oneMul p i.succ).map)
    (fun s hs hsk l ↦ by
      interval_cases s
      · exact (δ_map_succ (oneMul q i.succ) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact (δ_map_succ h l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact (hS.choose_spec l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact absurd rfl hsk
      · exact (δ_map_succ (oneMul p i.succ) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _))
  ofWindowFacesCastSucc hσ.choose fun l ↦
    (hσ.choose_spec l).trans (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)

/-- A product of pointed simplices in the direction `i.castSucc` is a product in the direction
`i.succ`, with the two factors exchanged. -/
noncomputable def swapSucc (h : MulStruct p q r i.castSucc) : MulStruct q p r i.succ :=
  have hσ := exists_window_filler (x := x) i
    (fun s t ↦ match s, t with
      | 0, 3 | 0, 4 | 1, 4 => q.map
      | 1, 2 | 2, 3 => p.map
      | 1, 3 => r.map
      | _, _ => const x) 1 (by norm_num)
    (fun s ↦ match s with
      | 0 => (mulOne q i.succ).map
      | 2 => (oneMul p i.succ).map
      | 3 => h.map
      | _ => (oneMul q i.castSucc).map)
    (fun s hs hsk l ↦ by
      interval_cases s
      · exact (δ_map_succ (mulOne q i.succ) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact absurd rfl hsk
      · exact (δ_map_succ (oneMul p i.succ) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact (δ_map_castSucc h l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)
      · exact (δ_map_castSucc (oneMul q i.castSucc) l).trans
          (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _))
  ofWindowFacesSucc hσ.choose fun l ↦
    (hσ.choose_spec l).trans (windowFaces_congr (fun t ht ↦ by interval_cases t <;> rfl) _ _)

/-- In a Kan complex, a product of pointed simplices of dimension at least two does not depend on
the order of the factors: a `MulStruct p q r j` gives a `MulStruct q p r j`, in every direction
`j`. -/
noncomputable def swap {j : Fin (n + 2)} (h : MulStruct p q r j) : MulStruct q p r j := by
  cases j using Fin.cases with
  | zero => exact (swapSucc (i := 0) h).ofSucc
  | succ i => exact swapSucc h.ofSucc

end

end PtSimplex.MulStruct

namespace KanComplex.π

variable {x : X _⦋0⦌} {n : ℕ} [KanComplex X]

/-- The homotopy groups `π (n + 2) X x` of a Kan complex are abelian. -/
noncomputable instance commGroup : CommGroup (π (n + 2) X x) where
  __ := (inferInstance : Group (π (n + 2) X x))
  mul_comm a b := by
    induction a with | mk p
    induction b with | mk q
    obtain ⟨r, ⟨h⟩⟩ := PtSimplex.MulStruct.nonempty p q (Fin.last (n + 1))
    rw [h.mul_eq, h.swap.mul_eq]

end KanComplex.π

end SSet
