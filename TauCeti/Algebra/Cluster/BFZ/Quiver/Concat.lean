/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Quiver.Basic

import Mathlib.Data.Fintype.BigOperators

/-!
# Amalgamation of concatenated double words and subword mutation localization

This module realizes the BFZ weighted ice quiver of any flattened double word `w = ws.flatten`
with `ws : List (List (Fin r × Bool))` as the amalgamation of the factor quivers `ws[a].bfzQuiver`
along their shared boundary vertices followed by defrosting the interior boundary vertices
(`List.bfzQuiver_of_flatten_eq`). It deduces compatibility with mutation at any mutable vertex
of any factor (`List.mutation_bfzQuiver_of_flatten_eq`) and shows that mutating at a mutable
vertex of factor `a` leaves all entries of `fullMatrix` with a row or column outside the image
of factor `a` unchanged (`List.fullMatrix_mutation_bfzQuiver_of_flatten_eq_of_notMem_range_row`,
`List.fullMatrix_mutation_bfzQuiver_of_flatten_eq_of_notMem_range_col`).

Binary concatenation (`List.bfzQuiver_append`, `List.mutation_bfzQuiver_append`) and three-word
subword mutation localization (`List.bfzQuiver_append_append`, `List.mutation_bfzQuiver_subword`,
`List.fullMatrix_mutation_bfzQuiver_subword_of_notMem_range_row`,
`List.fullMatrix_mutation_bfzQuiver_subword_of_notMem_range_col`) follow as immediate
specializations.

## References

* [A. Berenstein, S. Fomin, and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Math. J. 126 (2005), no. 1, 1–52,
  §2.2](https://arxiv.org/abs/math/0305434)
* [V. V. Fock and A. B. Goncharov, *Cluster ensembles, quantization and the dilogarithm*,
  Ann. Sci. Éc. Norm. Supér. (4) 42 (2009), no. 6, 865–930,
  §3.2](https://arxiv.org/abs/math/0311245)
* [L. Shen and D. Weng, *Cluster structures on double Bott–Samelson cells*, Forum Math. Sigma
  9 (2021), e66, Remark 3.6](https://arxiv.org/abs/1904.07992)
-/

public section

namespace List

open TauCeti

section FlattenHelpers

variable {α : Type*}

private theorem getElem_eq_of_eq {l₁ l₂ : List α} (h : l₁ = l₂) {k : ℕ}
    (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) :
    l₁[k] = l₂[k] := by
  subst h
  rfl

private theorem flatten_eq_take_append_drop (ws : List (List α)) (n : ℕ) :
    (ws.take n).flatten ++ (ws.drop n).flatten = ws.flatten := by
  rw [← List.flatten_append, List.take_append_drop]

private theorem length_flatten_take_le (ws : List (List α)) (n : ℕ) :
    (ws.take n).flatten.length ≤ ws.flatten.length := by
  have h := congrArg List.length (flatten_eq_take_append_drop ws n)
  rw [List.length_append] at h
  omega

private theorem flatten_take_succ (ws : List (List α)) (a : Fin ws.length) :
    (ws.take (a + 1)).flatten = (ws.take a).flatten ++ ws[(a : ℕ)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem a.isLt, Option.toList_some,
    List.flatten_append, List.flatten_singleton]

private theorem length_flatten_take_add_getElem_le (ws : List (List α)) (a : Fin ws.length) :
    (ws.take a).flatten.length + ws[(a : ℕ)].length ≤ ws.flatten.length := by
  have h := length_flatten_take_le ws (a + 1)
  rw [flatten_take_succ, List.length_append] at h
  exact h

private theorem length_flatten_take_le_of_lt (ws : List (List α)) {a b : Fin ws.length}
    (hab : a < b) :
    (ws.take a).flatten.length + ws[(a : ℕ)].length ≤ (ws.take b).flatten.length := by
  have htake : (ws.take b).take (a + 1) = ws.take (a + 1) := by
    rw [List.take_take, Nat.min_eq_left hab]
  have h := length_flatten_take_le (ws.take b) (a + 1)
  rw [htake, flatten_take_succ, List.length_append] at h
  exact h

private theorem flatten_decompose (ws : List (List α)) (a : Fin ws.length) :
    ws.flatten = (ws.take a).flatten ++ ws[(a : ℕ)] ++ (ws.drop (a + 1)).flatten := by
  have hsplit : ws.take (a + 1) ++ ws.drop (a + 1) = ws := List.take_append_drop (a + 1) ws
  have h := congrArg List.flatten hsplit
  rw [List.flatten_append, flatten_take_succ] at h
  exact h.symm

private theorem getElem_flatten_take {ws : List (List α)} {w : List α} (hw : ws.flatten = w)
    (a : Fin ws.length) (m : Fin ws[(a : ℕ)].length)
    (hlt : (ws.take a).flatten.length + m < w.length) :
    w[(ws.take a).flatten.length + m] = ws[(a : ℕ)][(m : ℕ)] := by
  have hd : w = (ws.take a).flatten ++ ws[(a : ℕ)] ++ (ws.drop (a + 1)).flatten :=
    hw.symm.trans (flatten_decompose ws a)
  have h1 : (ws.take a).flatten.length + m < ((ws.take a).flatten ++ ws[(a : ℕ)]).length := by
    rw [List.length_append]
    exact Nat.add_lt_add_left m.isLt _
  have h2 : (ws.take a).flatten.length + m <
      ((ws.take a).flatten ++ ws[(a : ℕ)] ++ (ws.drop (a + 1)).flatten).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  rw [getElem_eq_of_eq hd hlt h2, List.getElem_append_left h1,
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private theorem getElem_flatten_of_lt_take {ws : List (List α)} {w : List α}
    (hw : ws.flatten = w) (n : ℕ) {k : ℕ} (hk : k < (ws.take n).flatten.length)
    (hk' : k < w.length) :
    w[k] = (ws.take n).flatten[k] := by
  have hd : w = (ws.take n).flatten ++ (ws.drop n).flatten :=
    hw.symm.trans (flatten_eq_take_append_drop ws n).symm
  have h2 : k < ((ws.take n).flatten ++ (ws.drop n).flatten).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  rw [getElem_eq_of_eq hd hk' h2, List.getElem_append_left hk]

end FlattenHelpers

section FiniteConcat

variable {r : ℕ}

private theorem bfzLetter_castLE_flatten_take (ws : List (List (Fin r × Bool)))
    {w : List (Fin r × Bool)} (hw : ws.flatten = w) (n : ℕ)
    (hlen : r + (ws.take n).flatten.length ≤ r + w.length)
    (q : Fin (r + (ws.take n).flatten.length)) :
    bfzLetter w (Fin.castLE hlen q) = bfzLetter (ws.take n).flatten q := by
  by_cases hq : (q : ℕ) < r
  · have hq₁ : Fin.castLE hlen q = (⟨q, hq⟩ : Fin r).castAdd w.length := Fin.ext rfl
    have hq₂ : q = (⟨q, hq⟩ : Fin r).castAdd (ws.take n).flatten.length := Fin.ext rfl
    conv_lhs => rw [hq₁]
    conv_rhs => rw [hq₂]
    rw [bfzLetter_castAdd, bfzLetter_castAdd]
  · let m₁ : Fin (ws.take n).flatten.length := ⟨(q : ℕ) - r, by omega⟩
    let m₂ : Fin w.length := ⟨(q : ℕ) - r, by omega⟩
    have hq₁ : Fin.castLE hlen q = m₂.natAdd r := Fin.ext (by dsimp [m₂]; omega)
    have hq₂ : q = m₁.natAdd r := Fin.ext (by dsimp [m₁]; omega)
    rw [hq₁, hq₂, bfzLetter_natAdd, bfzLetter_natAdd, List.get_eq_getElem, List.get_eq_getElem]
    exact getElem_flatten_of_lt_take hw n m₁.isLt m₂.isLt

private noncomputable def bfzFlattenEquivSelf (ws : List (List (Fin r × Bool))) :
    ((a : Fin ws.length) × Fin ws[(a : ℕ)].length) ≃ Fin ws.flatten.length :=
  Equiv.ofBijective
    (fun p ↦ ⟨(ws.take p.1).flatten.length + p.2, by
      have h := length_flatten_take_add_getElem_le ws p.1
      have hm := p.2.isLt
      omega⟩)
    ⟨by
      rintro ⟨a, m₁⟩ ⟨b, m₂⟩ h
      have hval : (ws.take a).flatten.length + m₁ = (ws.take b).flatten.length + m₂ :=
        congrArg Fin.val h
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hle := length_flatten_take_le_of_lt ws hab
        omega
      · exact congrArg (Sigma.mk a) (Fin.ext (by omega))
      · have hle := length_flatten_take_le_of_lt ws hba
        omega, by
      intro k
      induction ws with
      | nil =>
        have hk := k.isLt
        simp at hk
      | cons hd tl ih =>
        by_cases hk : (k : ℕ) < hd.length
        · refine ⟨⟨0, ⟨k, hk⟩⟩, Fin.ext (by simp)⟩
        · have htl : (k : ℕ) - hd.length < tl.flatten.length := by
            have hlt := k.isLt
            simp only [List.flatten_cons, List.length_append] at hlt
            omega
          obtain ⟨⟨a, m⟩, ha⟩ := ih ⟨(k : ℕ) - hd.length, htl⟩
          refine ⟨⟨a.succ, m⟩, Fin.ext ?_⟩
          have ha' := congrArg Fin.val ha
          dsimp only at ha' ⊢
          simp only [Fin.val_succ, List.take_succ_cons, List.flatten_cons, List.length_append]
          omega⟩

private noncomputable def bfzFlattenEquiv (ws : List (List (Fin r × Bool)))
    {w : List (Fin r × Bool)} (hw : ws.flatten = w) :
    ((a : Fin ws.length) × Fin ws[(a : ℕ)].length) ≃ Fin w.length :=
  (bfzFlattenEquivSelf ws).trans (finCongr (congrArg List.length hw))

private theorem bfzFlattenEquiv_val (ws : List (List (Fin r × Bool)))
    {w : List (Fin r × Bool)} (hw : ws.flatten = w)
    (a : Fin ws.length) (m : Fin ws[(a : ℕ)].length) :
    ((bfzFlattenEquiv ws hw ⟨a, m⟩ : Fin w.length) : ℕ) =
      (ws.take a).flatten.length + m :=
  rfl

/-- Vertex embedding of the factor word `ws[a]` into the flattened word `w = ws.flatten`.
Negative-prefix vertex `i.rev.castAdd _` maps to the final occurrence of colour `i` in the
preceding prefix `(ws.take a).flatten`; word position `m.natAdd r` maps to
`((ws.take a).flatten.length + m).natAdd r`. -/
@[expose] def bfzBlockEmb (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) (a : Fin ws.length) :
    Fin (r + ws[(a : ℕ)].length) ↪ Fin (r + w.length) where
  toFun k :=
    if hk : (k : ℕ) < r then
      Fin.castLE (Nat.add_le_add_left (by
        have h := congrArg List.length
          (hw.symm.trans ((congrArg List.flatten (List.take_append_drop a ws)).symm.trans
            (List.flatten_append (L₁ := ws.take a) (L₂ := ws.drop a))))
        rw [List.length_append] at h
        omega) r)
        (bfzLastOccurrence (ws.take a).flatten (⟨k, hk⟩ : Fin r).rev)
    else
      ⟨(ws.take a).flatten.length + (k : ℕ), by
        have hsplit : ws.take (a + 1) ++ ws.drop (a + 1) = ws := List.take_append_drop (a + 1) ws
        have h1 : (ws.take (a + 1)).flatten = (ws.take a).flatten ++ ws[(a : ℕ)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem a.isLt, Option.toList_some,
            List.flatten_append, List.flatten_singleton]
        have hlen := congrArg List.length (hw.symm.trans (congrArg List.flatten hsplit).symm)
        rw [List.flatten_append, h1, List.length_append, List.length_append] at hlen
        omega⟩
  inj' u v h := by
    have hlt : ∀ {q : Fin (r + ws[(a : ℕ)].length)} (hq : (q : ℕ) < r),
        ((bfzLastOccurrence (ws.take a).flatten (⟨q, hq⟩ : Fin r).rev : Fin _) : ℕ) <
          r + (ws.take a).flatten.length :=
      fun _ ↦ Fin.isLt _
    by_cases hu : (u : ℕ) < r <;> by_cases hv : (v : ℕ) < r
    · simp only [hu, hv, ↓reduceDIte] at h
      have hl : (bfzLetter w (Fin.castLE _
          (bfzLastOccurrence (ws.take a).flatten (⟨u, hu⟩ : Fin r).rev))).1 =
          (bfzLetter w (Fin.castLE _
          (bfzLastOccurrence (ws.take a).flatten (⟨v, hv⟩ : Fin r).rev))).1 :=
        congrArg (fun p ↦ (bfzLetter w p).1) h
      rw [bfzLetter_castLE_flatten_take ws hw a, bfzLetter_castLE_flatten_take ws hw a,
        bfzLetter_bfzLastOccurrence_fst, bfzLetter_bfzLastOccurrence_fst] at hl
      have hrev := congrArg Fin.rev hl
      rw [Fin.rev_rev, Fin.rev_rev] at hrev
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) hrev)
    · exfalso
      have hval := congrArg Fin.val h
      simp only [hu, hv, ↓reduceDIte, Fin.val_castLE] at hval
      have := hlt hu
      omega
    · exfalso
      have hval := congrArg Fin.val h
      simp only [hu, hv, ↓reduceDIte, Fin.val_castLE] at hval
      have := hlt hv
      omega
    · have hval := congrArg Fin.val h
      simp only [hu, hv, ↓reduceDIte] at hval
      exact Fin.ext (by omega)

@[simp]
theorem bfzBlockEmb_castAdd (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) (a : Fin ws.length) (i : Fin r) :
    bfzBlockEmb ws hw a (i.castAdd ws[(a : ℕ)].length) =
      Fin.castLE (Nat.add_le_add_left (by
        have h := congrArg List.length
          (hw.symm.trans ((congrArg List.flatten (List.take_append_drop a ws)).symm.trans
            (List.flatten_append (L₁ := ws.take a) (L₂ := ws.drop a))))
        rw [List.length_append] at h
        omega) r)
        (bfzLastOccurrence (ws.take a).flatten i.rev) := by
  simp [bfzBlockEmb, i.isLt]

@[simp]
theorem bfzBlockEmb_natAdd (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) (a : Fin ws.length) (m : Fin ws[(a : ℕ)].length) :
    bfzBlockEmb ws hw a (m.natAdd r) =
      (⟨(ws.take a).flatten.length + m, by
        have h := congrArg List.length hw
        have hm := m.isLt
        have hle : (ws.take a).flatten.length + ws[(a : ℕ)].length ≤ ws.flatten.length := by
          have h1 := congrArg List.length
            ((congrArg List.flatten (List.take_append_drop (a + 1) ws)).symm.trans
              (List.flatten_append (L₁ := ws.take (a + 1)) (L₂ := ws.drop (a + 1))))
          have h2 : (ws.take (a + 1)).flatten = (ws.take a).flatten ++ ws[(a : ℕ)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem a.isLt, Option.toList_some,
              List.flatten_append, List.flatten_singleton]
          rw [h2, List.length_append, List.length_append] at h1
          omega
        omega⟩ : Fin w.length).natAdd r := by
  have hnr : ¬ r + (m : ℕ) < r := by omega
  exact Fin.ext (by simp [bfzBlockEmb, hnr]; omega)

@[simp]
theorem bfzLetter_bfzBlockEmb_fst (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) (a : Fin ws.length) (k : Fin (r + ws[(a : ℕ)].length)) :
    (bfzLetter w (bfzBlockEmb ws hw a k)).1 = (bfzLetter ws[(a : ℕ)] k).1 := by
  by_cases hk : (k : ℕ) < r
  · have hk' : k = (⟨k, hk⟩ : Fin r).castAdd ws[(a : ℕ)].length := Fin.ext rfl
    rw [hk', bfzBlockEmb_castAdd, bfzLetter_castLE_flatten_take ws hw a,
      bfzLetter_bfzLastOccurrence_fst, bfzLetter_castAdd]
  · let m : Fin ws[(a : ℕ)].length := ⟨(k : ℕ) - r, by omega⟩
    have hm : k = m.natAdd r := Fin.ext (by dsimp [m]; omega)
    rw [hm, bfzBlockEmb_natAdd, bfzLetter_natAdd, bfzLetter_natAdd,
      List.get_eq_getElem, List.get_eq_getElem]
    exact congrArg Prod.fst (getElem_flatten_take hw a m _)

private theorem le_bfzLastOccurrenceBefore_of_lt (w : List (Fin r × Bool)) (i : Fin r)
    (m : Fin w.length) {l : Fin (r + w.length)} (hl : l < m.natAdd r)
    (hcol : (bfzLetter w l).1 = i) :
    l ≤ bfzLastOccurrenceBefore w i m := by
  by_contra hgt
  have hlt := not_le.mp hgt
  have hsucc := ((bfzLastOccurrenceBefore_eq_iff w i m _).mp rfl).2.2
  have hs := bfzSuccessor_le w hlt (hcol.trans (bfzLetter_bfzLastOccurrenceBefore_fst w i m).symm)
  exact not_lt_of_ge (WithTop.coe_le_coe.mp (le_trans hsucc hs)) hl

private theorem not_lt_of_bfzLastOccurrenceBefore_in_block (ws : List (List (Fin r × Bool)))
    (a : Fin ws.length) (i : Fin r) (m : Fin ws[(a : ℕ)].length)
    {l : Fin (r + ws.flatten.length)}
    (hl_ge : r + (ws.take a).flatten.length ≤ (l : ℕ))
    (hl_lt : (l : ℕ) < r + (ws.take a).flatten.length + m)
    (hlcol : (bfzLetter ws.flatten l).1 = i) :
    let l₀ : Fin ws[(a : ℕ)].length := ⟨(l : ℕ) - (r + (ws.take a).flatten.length), by omega⟩
    l₀.natAdd r ≤ bfzLastOccurrenceBefore ws[(a : ℕ)] i m := by
  intro l₀
  have hl₀ : l₀.natAdd r < m.natAdd r := by
    rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
    dsimp only [l₀]
    omega
  have hcol₀ : (bfzLetter ws[(a : ℕ)] (l₀.natAdd r)).1 = i := by
    rw [bfzLetter_natAdd, List.get_eq_getElem]
    have hl' : (l : ℕ) - r = (ws.take a).flatten.length + l₀ := by dsimp [l₀]; omega
    have hl'' : l = (⟨(l : ℕ) - r, by omega⟩ : Fin ws.flatten.length).natAdd r :=
      Fin.ext (by simp; omega)
    rw [hl'', bfzLetter_natAdd, List.get_eq_getElem] at hlcol
    have hget := getElem_flatten_take rfl a l₀ (by have := l.isLt; omega)
    simp only [← hl'] at hget
    exact (congrArg Prod.fst hget).symm.trans hlcol
  exact le_bfzLastOccurrenceBefore_of_lt ws[(a : ℕ)] i m hl₀ hcol₀

private theorem bfzBlockEmb_bfzLastOccurrenceBefore_lt_aux (ws : List (List (Fin r × Bool)))
    (a : Fin ws.length) (i : Fin r) (m : Fin ws[(a : ℕ)].length)
    (hlt : (bfzLastOccurrenceBefore ws[(a : ℕ)] i m : ℕ) < r) :
    bfzBlockEmb ws rfl a (bfzLastOccurrenceBefore ws[(a : ℕ)] i m) =
      ws.flatten.bfzLastOccurrenceBefore i ⟨(ws.take a).flatten.length + m, by
        have h := length_flatten_take_add_getElem_le ws a
        have hm := m.isLt
        omega⟩ := by
  set mW : Fin ws.flatten.length := ⟨(ws.take a).flatten.length + m, by
    have h := length_flatten_take_add_getElem_le ws a
    have hm := m.isLt
    omega⟩
  have hpre : bfzLastOccurrenceBefore ws[(a : ℕ)] i m =
      i.rev.castAdd ws[(a : ℕ)].length :=
    (bfzLetter_fst_eq_iff_of_lt ws[(a : ℕ)] i hlt).mp
      (bfzLetter_bfzLastOccurrenceBefore_fst ws[(a : ℕ)] i m)
  rw [hpre, bfzBlockEmb_castAdd, Fin.rev_rev]
  symm
  rw [bfzLastOccurrenceBefore_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [bfzLetter_castLE_flatten_take ws rfl a, bfzLetter_bfzLastOccurrence_fst]
  · rw [Fin.lt_def, Fin.val_castLE, Fin.val_natAdd]
    have h1 := (bfzLastOccurrence (ws.take a).flatten i).isLt
    dsimp only [mW]
    omega
  · by_contra hlt2
    obtain ⟨l, hl_succ, hl_lt⟩ := WithTop.lt_iff_exists_coe.mp (not_le.mp hlt2)
    obtain ⟨hl1, hl2⟩ := lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq ws.flatten hl_succ
    rw [bfzLetter_castLE_flatten_take ws rfl a, bfzLetter_bfzLastOccurrence_fst] at hl2
    have hl_lt' : (l : ℕ) < r + (ws.take a).flatten.length + m := by
      have h := WithTop.coe_lt_coe.mp hl_lt
      rw [Fin.lt_def, Fin.val_natAdd] at h
      dsimp only [mW] at h
      omega
    by_cases hlp : (l : ℕ) < r + (ws.take a).flatten.length
    · let l' : Fin (r + (ws.take a).flatten.length) := ⟨l, hlp⟩
      have h_le : l' ≤ bfzLastOccurrence (ws.take a).flatten i := by
        have h := le_bfzLastOccurrence (ws.take a).flatten (k := l')
        have hl' : Fin.castLE (Nat.add_le_add_left (length_flatten_take_le ws a) r) l' = l :=
          Fin.ext rfl
        have hcol' : (bfzLetter (ws.take a).flatten l').1 = i := by
          rw [← bfzLetter_castLE_flatten_take ws rfl a
            (Nat.add_le_add_left (length_flatten_take_le ws a) r) l', hl']
          exact hl2
        rwa [hcol'] at h
      have hval := Fin.lt_def.mp hl1
      simp only [Fin.val_castLE] at hval
      exact not_lt_of_ge (Fin.le_def.mp h_le) hval
    · have hle' := not_lt_of_bfzLastOccurrenceBefore_in_block ws a i m (not_lt.mp hlp) hl_lt' hl2
      rw [hpre] at hle'
      have hval := Fin.le_def.mp hle'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega

private theorem bfzBlockEmb_bfzLastOccurrenceBefore_ge_aux (ws : List (List (Fin r × Bool)))
    (a : Fin ws.length) (i : Fin r) (m : Fin ws[(a : ℕ)].length)
    (hge : r ≤ (bfzLastOccurrenceBefore ws[(a : ℕ)] i m : ℕ)) :
    bfzBlockEmb ws rfl a (bfzLastOccurrenceBefore ws[(a : ℕ)] i m) =
      ws.flatten.bfzLastOccurrenceBefore i ⟨(ws.take a).flatten.length + m, by
        have h := length_flatten_take_add_getElem_le ws a
        have hm := m.isLt
        omega⟩ := by
  set mW : Fin ws.flatten.length := ⟨(ws.take a).flatten.length + m, by
    have h := length_flatten_take_add_getElem_le ws a
    have hm := m.isLt
    omega⟩
  have hm_lt := bfzLastOccurrenceBefore_lt ws[(a : ℕ)] i m
  let k : Fin ws[(a : ℕ)].length := ⟨(bfzLastOccurrenceBefore ws[(a : ℕ)] i m : ℕ) - r, by
    have hk_lt := Fin.lt_def.mp hm_lt
    simp only [Fin.val_natAdd] at hk_lt
    omega⟩
  have hk_eq : bfzLastOccurrenceBefore ws[(a : ℕ)] i m = k.natAdd r :=
    Fin.ext (by dsimp [k]; omega)
  let kW : Fin ws.flatten.length := ⟨(ws.take a).flatten.length + k, by
    have h := length_flatten_take_add_getElem_le ws a
    omega⟩
  rw [hk_eq, bfzBlockEmb_natAdd]
  symm
  rw [bfzLastOccurrenceBefore_eq_iff]
  have hcolk : (ws.flatten[(kW : ℕ)]).1 = i := by
    have hcol := bfzLetter_bfzLastOccurrenceBefore_fst ws[(a : ℕ)] i m
    rw [hk_eq, bfzLetter_natAdd, List.get_eq_getElem] at hcol
    exact (congrArg Prod.fst (getElem_flatten_take rfl a k _)).trans hcol
  refine ⟨by rw [bfzLetter_natAdd, List.get_eq_getElem]; exact hcolk, ?_, ?_⟩
  · have hk' := Fin.lt_def.mp hm_lt
    rw [hk_eq, Fin.val_natAdd, Fin.val_natAdd] at hk'
    rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
    dsimp only [mW]
    omega
  · by_contra hlt2
    obtain ⟨l, hl_succ, hl_lt⟩ := WithTop.lt_iff_exists_coe.mp (not_le.mp hlt2)
    obtain ⟨hl1, hl2⟩ := lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq ws.flatten hl_succ
    rw [bfzLetter_natAdd, List.get_eq_getElem, hcolk] at hl2
    have hl_gt : r + (ws.take a).flatten.length + k < (l : ℕ) := by
      have h := Fin.lt_def.mp hl1
      rw [Fin.val_natAdd] at h
      dsimp only [kW] at h
      omega
    have hl_lt' : (l : ℕ) < r + (ws.take a).flatten.length + m := by
      have h := WithTop.coe_lt_coe.mp hl_lt
      rw [Fin.lt_def, Fin.val_natAdd] at h
      dsimp only [mW] at h
      omega
    have hle' := not_lt_of_bfzLastOccurrenceBefore_in_block ws a i m (by omega) hl_lt' hl2
    rw [hk_eq] at hle'
    have hval := Fin.le_def.mp hle'
    simp only [Fin.val_natAdd] at hval
    omega

theorem bfzBlockEmb_bfzFactorEmb (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) (a : Fin ws.length) (m : Fin ws[(a : ℕ)].length) (x : Fin r ⊕ Unit) :
    bfzBlockEmb ws hw a (ws[(a : ℕ)].bfzFactorEmb m x) =
      w.bfzFactorEmb ⟨(ws.take a).flatten.length + m, by
        have h := length_flatten_take_add_getElem_le ws a
        have hm := m.isLt
        have hlen := congrArg List.length hw
        omega⟩ x := by
  subst hw
  rcases x with i | ⟨⟨⟩⟩
  · rw [bfzFactorEmb_inl, bfzFactorEmb_inl]
    by_cases hlt : (bfzLastOccurrenceBefore ws[(a : ℕ)] i m : ℕ) < r
    · exact bfzBlockEmb_bfzLastOccurrenceBefore_lt_aux ws a i m hlt
    · exact bfzBlockEmb_bfzLastOccurrenceBefore_ge_aux ws a i m (not_lt.mp hlt)
  · simp

private theorem bfzBlock_disjoint_lt {ws : List (List (Fin r × Bool))}
    {a b : Fin ws.length} (hab : a < b)
    (k : {k : Fin (r + ws[(a : ℕ)].length) // IsBfzExchangeable ws[(a : ℕ)] k})
    (v : Fin (r + ws[(b : ℕ)].length)) :
    bfzBlockEmb ws rfl a k.val ≠ bfzBlockEmb ws rfl b v := by
  intro h
  obtain ⟨hk_ge, l, hkl, hcol⟩ := (isBfzExchangeable_iff ws[(a : ℕ)] k.val).mp k.property
  have hle_ab := length_flatten_take_le_of_lt ws hab
  let k₀ : Fin ws[(a : ℕ)].length := ⟨(k.val : ℕ) - r, by omega⟩
  have hk₀ : k.val = k₀.natAdd r := Fin.ext (by dsimp [k₀]; omega)
  have hval := congrArg Fin.val h
  rw [hk₀, bfzBlockEmb_natAdd, Fin.val_natAdd] at hval
  by_cases hvb : (v : ℕ) < r
  · have hv₀ : v = (⟨v, hvb⟩ : Fin r).castAdd ws[(b : ℕ)].length := Fin.ext rfl
    rw [hv₀, bfzBlockEmb_castAdd, Fin.val_castLE] at hval
    have hk_lt_l := Fin.lt_def.mp hkl
    have hcol_v : (⟨v, hvb⟩ : Fin r).rev = (bfzLetter ws[(a : ℕ)] k.val).1 := by
      have hl := congrArg (fun p ↦ (bfzLetter ws.flatten p).1) h
      rw [bfzLetter_bfzBlockEmb_fst, bfzLetter_bfzBlockEmb_fst] at hl
      rw [hv₀, bfzLetter_castAdd] at hl
      exact hl.symm
    have hlb : r ≤ (l : ℕ) := le_trans hk_ge (le_of_lt hk_lt_l)
    let l' : Fin (r + (ws.take b).flatten.length) :=
      ⟨(ws.take a).flatten.length + l, by omega⟩
    have hl'_col : (bfzLetter (ws.take b).flatten l').1 = (bfzLetter ws[(a : ℕ)] k.val).1 := by
      let l₀ : Fin ws[(a : ℕ)].length := ⟨(l : ℕ) - r, by omega⟩
      have hl₀ : l = l₀.natAdd r := Fin.ext (by dsimp [l₀]; omega)
      rw [hl₀, bfzLetter_natAdd, List.get_eq_getElem] at hcol
      have hl'' : l' = (⟨(ws.take a).flatten.length + l₀, by
          have := l₀.isLt; omega⟩ : Fin (ws.take b).flatten.length).natAdd r :=
        Fin.ext (by dsimp [l', l₀]; omega)
      rw [hl'', bfzLetter_natAdd, List.get_eq_getElem]
      have htake : (ws.take b).take a = ws.take a := by
        rw [List.take_take, Nat.min_eq_left (le_of_lt hab)]
      have ha' : (a : ℕ) < (ws.take b).length := by simp [hab]
      have helem := getElem_flatten_take (w := (ws.take b).flatten) rfl ⟨a, ha'⟩
        ⟨(l₀ : ℕ), by simp [l₀.isLt]⟩ (by dsimp only; rw [htake]; have := l₀.isLt; omega)
      simp only [htake, List.getElem_take] at helem
      exact (congrArg Prod.fst helem).trans hcol
    have h_max := le_bfzLastOccurrence (ws.take b).flatten (k := l')
    rw [hl'_col, ← hcol_v] at h_max
    have hle_max := Fin.le_def.mp h_max
    dsimp only [l', k₀] at hle_max hval
    omega
  · let v₀ : Fin ws[(b : ℕ)].length := ⟨(v : ℕ) - r, by omega⟩
    have hv₀ : v = v₀.natAdd r := Fin.ext (by dsimp [v₀]; omega)
    rw [hv₀, bfzBlockEmb_natAdd, Fin.val_natAdd] at hval
    dsimp only [k₀] at hval
    have := k₀.isLt
    omega

theorem bfzBlock_disjoint (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) :
    ∀ a b : Fin ws.length, a ≠ b →
      ∀ (k : {k : Fin (r + ws[(a : ℕ)].length) // IsBfzExchangeable ws[(a : ℕ)] k})
        (v : Fin (r + ws[(b : ℕ)].length)),
        bfzBlockEmb ws hw a (ws[(a : ℕ)].bfzExchangeableEmb k) ≠ bfzBlockEmb ws hw b v := by
  subst hw
  intro a b hab k v h
  rcases lt_or_gt_of_ne hab with h1 | h2
  · exact bfzBlock_disjoint_lt h1 k v h
  · have hk_ge := ((isBfzExchangeable_iff ws[(a : ℕ)] k.val).mp k.property).1
    let k₀ : Fin ws[(a : ℕ)].length := ⟨(k.val : ℕ) - r, by omega⟩
    have hk₀ : ws[(a : ℕ)].bfzExchangeableEmb k = k₀.natAdd r := Fin.ext (by dsimp [k₀]; omega)
    have hval := congrArg Fin.val h
    have hle_ba := length_flatten_take_le_of_lt ws h2
    rw [hk₀, bfzBlockEmb_natAdd, Fin.val_natAdd] at hval
    by_cases hvb : (v : ℕ) < r
    · have hv₀ : v = (⟨v, hvb⟩ : Fin r).castAdd ws[(b : ℕ)].length := Fin.ext rfl
      rw [hv₀, bfzBlockEmb_castAdd, Fin.val_castLE] at hval
      have := (bfzLastOccurrence (ws.take b).flatten (⟨v, hvb⟩ : Fin r).rev).isLt
      dsimp only at hval
      omega
    · let v₀ : Fin ws[(b : ℕ)].length := ⟨(v : ℕ) - r, by omega⟩
      have hv₀ : v = v₀.natAdd r := Fin.ext (by dsimp [v₀]; omega)
      rw [hv₀, bfzBlockEmb_natAdd, Fin.val_natAdd] at hval
      dsimp only at hval
      have := v₀.isLt
      omega

/-- Amalgamation of the BFZ weighted ice quivers `ws[a].bfzQuiver` over an arbitrary finite
word decomposition `ws` with `ws.flatten = w`. -/
noncomputable def bfzFlattenAmalgamate (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver (WeightedIceQuiver.amalgamateRow
      (fun a : Fin ws.length ↦ ws[(a : ℕ)].bfzExchangeableEmb)
      (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw)) :=
  WeightedIceQuiver.amalgamate
    (fun a : Fin ws.length ↦ ws[(a : ℕ)].bfzExchangeableEmb)
    (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw)
    (fun a ↦ ws[(a : ℕ)].bfzQuiver A s hs hA)
    (fun v ↦ s (bfzLetter w v).1) (fun v ↦ hs (bfzLetter w v).1)
    (fun a v ↦ by simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst ws hw])

theorem fullMatrix_bfzFlattenAmalgamate (ws : List (List (Fin r × Bool)))
    {w : List (Fin r × Bool)} (hw : ws.flatten = w) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzFlattenAmalgamate ws hw A s hs hA).fullMatrix =
      (w.bfzFrozenQuiver A s hs hA).fullMatrix := by
  rw [bfzFlattenAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate, fullMatrix_bfzFrozenQuiver]
  have hrow (a : Fin ws.length) :
      ((ws[(a : ℕ)].bfzQuiver A s hs hA).fullMatrix).extendByZero
          (bfzBlockEmb ws hw a) (bfzBlockEmb ws hw a) =
        ∑ m : Fin ws[(a : ℕ)].length,
          (bfzElementaryMatrix A w[(bfzFlattenEquiv ws hw ⟨a, m⟩ : ℕ)]).extendByZero
            (w.bfzFactorEmb (bfzFlattenEquiv ws hw ⟨a, m⟩))
            (w.bfzFactorEmb (bfzFlattenEquiv ws hw ⟨a, m⟩)) := by
    rw [fullMatrix_bfzQuiver, fullMatrix_bfzFrozenQuiver, Matrix.extendByZero_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_eq : (⟨(ws.take a).flatten.length + m, by
        have h := length_flatten_take_add_getElem_le ws a
        have hm := m.isLt
        have hlen := congrArg List.length hw
        omega⟩ : Fin w.length) = bfzFlattenEquiv ws hw ⟨a, m⟩ :=
      Fin.ext (bfzFlattenEquiv_val ws hw a m).symm
    have hcomp : ((ws[(a : ℕ)].bfzFactorEmb m).trans (bfzBlockEmb ws hw a)) =
        w.bfzFactorEmb (bfzFlattenEquiv ws hw ⟨a, m⟩) :=
      Function.Embedding.ext fun x ↦ by
        rw [Function.Embedding.trans_apply, bfzBlockEmb_bfzFactorEmb ws hw a m x]
        exact congrArg (fun idx ↦ w.bfzFactorEmb idx x) hm_eq
    rw [Matrix.extendByZero_extendByZero, hcomp]
    congr 2
    exact (getElem_flatten_take hw a m _).symm
  simp_rw [hrow]
  have hsig :
      (∑ a : Fin ws.length, ∑ m : Fin ws[(a : ℕ)].length,
        (bfzElementaryMatrix A w[(bfzFlattenEquiv ws hw ⟨a, m⟩ : ℕ)]).extendByZero
          (w.bfzFactorEmb (bfzFlattenEquiv ws hw ⟨a, m⟩))
          (w.bfzFactorEmb (bfzFlattenEquiv ws hw ⟨a, m⟩))) =
        ∑ p : (a : Fin ws.length) × Fin ws[(a : ℕ)].length,
          (bfzElementaryMatrix A w[(bfzFlattenEquiv ws hw p : ℕ)]).extendByZero
            (w.bfzFactorEmb (bfzFlattenEquiv ws hw p))
            (w.bfzFactorEmb (bfzFlattenEquiv ws hw p)) :=
    (Fintype.sum_sigma (f := fun p : (a : Fin ws.length) × Fin ws[(a : ℕ)].length ↦
      (bfzElementaryMatrix A w[(bfzFlattenEquiv ws hw p : ℕ)]).extendByZero
        (w.bfzFactorEmb (bfzFlattenEquiv ws hw p))
        (w.bfzFactorEmb (bfzFlattenEquiv ws hw p)))).symm
  rw [hsig]
  exact Fintype.sum_equiv (bfzFlattenEquiv ws hw) _ _ (fun _ ↦ rfl)

theorem isIntegralAt_bfzFlattenAmalgamate (ws : List (List (Fin r × Bool)))
    {w : List (Fin r × Bool)} (hw : ws.flatten = w) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (v : {k : Fin (r + w.length) // IsBfzExchangeable w k}) :
    (bfzFlattenAmalgamate ws hw A s hs hA).IsIntegralAt v.val := by
  rw [WeightedIceQuiver.isIntegralAt_iff, fullMatrix_bfzFlattenAmalgamate]
  exact (WeightedIceQuiver.isIntegralAt_iff _).mp
    (w.isIntegralAt_bfzFrozenQuiver A s hs hA v)

/-- Embedding of the factor-internal exchangeable vertices into the exchangeable vertices of
the flattened word `w = ws.flatten`. -/
@[expose] def bfzBlockMutableEmb (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) :
    (Σ a : Fin ws.length,
      {k : Fin (r + ws[(a : ℕ)].length) // IsBfzExchangeable ws[(a : ℕ)] k}) ↪
      {k : Fin (r + w.length) // IsBfzExchangeable w k} where
  toFun | ⟨a, k⟩ => ⟨bfzBlockEmb ws hw a k.val, by
    obtain ⟨hk_ge, l, hkl, hcol⟩ := (isBfzExchangeable_iff ws[(a : ℕ)] k.val).mp k.property
    rw [isBfzExchangeable_iff]
    let k₀ : Fin ws[(a : ℕ)].length := ⟨(k.val : ℕ) - r, by omega⟩
    let l₀ : Fin ws[(a : ℕ)].length := ⟨(l : ℕ) - r, by
      have := Fin.lt_def.mp hkl; have := l.isLt; omega⟩
    have hk₀ : k.val = k₀.natAdd r := Fin.ext (by dsimp [k₀]; omega)
    have hl₀ : l = l₀.natAdd r := Fin.ext (by
      have := Fin.lt_def.mp hkl; dsimp [l₀]; omega)
    refine ⟨?_, bfzBlockEmb ws hw a l, ?_, ?_⟩
    · rw [hk₀, bfzBlockEmb_natAdd, Fin.val_natAdd]
      exact Nat.le_add_right r _
    · rw [hk₀, hl₀, bfzBlockEmb_natAdd, bfzBlockEmb_natAdd, Fin.lt_def, Fin.val_natAdd,
        Fin.val_natAdd]
      have hk_lt_l := Fin.lt_def.mp hkl
      rw [hk₀, hl₀, Fin.val_natAdd, Fin.val_natAdd] at hk_lt_l
      exact Nat.add_lt_add_left (Nat.add_lt_add_left (by omega) _) _
    · rw [bfzLetter_bfzBlockEmb_fst ws hw, bfzLetter_bfzBlockEmb_fst ws hw, hcol]⟩
  inj' p₁ p₂ h := by
    dsimp only at h
    have hval := congrArg Subtype.val h
    rcases p₁ with ⟨a₁, k₁⟩
    rcases p₂ with ⟨a₂, k₂⟩
    by_cases ha : a₁ = a₂
    · subst ha
      exact congrArg (Sigma.mk a₁) (Subtype.ext ((bfzBlockEmb ws hw a₁).injective hval))
    · exact (bfzBlock_disjoint ws hw a₁ a₂ ha k₁ k₂.val hval).elim

theorem bfzBlockMutableEmb_row (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w)
    (p : Σ a : Fin ws.length,
      {k : Fin (r + ws[(a : ℕ)].length) // IsBfzExchangeable ws[(a : ℕ)] k}) :
    w.bfzExchangeableEmb (bfzBlockMutableEmb ws hw p) =
      WeightedIceQuiver.amalgamateRow
        (fun a : Fin ws.length ↦ ws[(a : ℕ)].bfzExchangeableEmb)
        (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw) p := by
  rcases p with ⟨a, k⟩
  rw [WeightedIceQuiver.amalgamateRow_apply]
  rfl

/-- Defrosting the interior boundary vertices of the amalgamation of `ws[a].bfzQuiver` recovers
`w.bfzQuiver` for `w = ws.flatten`. -/
theorem bfzQuiver_of_flatten_eq (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)}
    (hw : ws.flatten = w) (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzFlattenAmalgamate ws hw A s hs hA).defrost
        (bfzBlockMutableEmb ws hw) w.bfzExchangeableEmb
        (bfzBlockMutableEmb_row ws hw)
        (fun k _ ↦ w.bfzExchangeableEmb_apply k ▸
          isIntegralAt_bfzFlattenAmalgamate ws hw A s hs hA k) =
      w.bfzQuiver A s hs hA := by
  apply WeightedIceQuiver.ext_weight_fullMatrix
  · ext v
    simp [bfzFlattenAmalgamate, weight_bfzQuiver]
  · rw [WeightedIceQuiver.fullMatrix_defrost, fullMatrix_bfzFlattenAmalgamate, fullMatrix_bfzQuiver]

/-- Mutating `w.bfzQuiver` at an exchangeable vertex coming from block `a` of `ws` agrees with
mutating `ws[a].bfzQuiver` before amalgamating and defrosting. -/
theorem mutation_bfzQuiver_of_flatten_eq (ws : List (List (Fin r × Bool)))
    {w : List (Fin r × Bool)} (hw : ws.flatten = w) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (a : Fin ws.length)
    (k : {k : Fin (r + ws[(a : ℕ)].length) // IsBfzExchangeable ws[(a : ℕ)] k}) :
    ((w.bfzQuiver A s hs hA).mutation (bfzBlockMutableEmb ws hw ⟨a, k⟩)) =
      (WeightedIceQuiver.amalgamate
          (fun b : Fin ws.length ↦ ws[(b : ℕ)].bfzExchangeableEmb)
          (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw)
          (Function.update (fun b ↦ ws[(b : ℕ)].bfzQuiver A s hs hA) a
            ((ws[(a : ℕ)].bfzQuiver A s hs hA).mutation k))
          (fun v ↦ s (bfzLetter w v).1) (fun v ↦ hs (bfzLetter w v).1)
          (fun b v ↦ by
            by_cases hba : b = a
            · subst hba; simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst ws hw]
            · simp [hba, weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst ws hw])).defrost
        (bfzBlockMutableEmb ws hw) w.bfzExchangeableEmb
        (bfzBlockMutableEmb_row ws hw)
        (fun l _ ↦ by
          have hmut := WeightedIceQuiver.mutation_amalgamate
            (fun b : Fin ws.length ↦ ws[(b : ℕ)].bfzExchangeableEmb)
            (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw)
            (fun b ↦ ws[(b : ℕ)].bfzQuiver A s hs hA)
            (fun v ↦ s (bfzLetter w v).1) (fun v ↦ hs (bfzLetter w v).1)
            (fun b v ↦ by simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst ws hw])
            a k
          have hint := ((bfzFlattenAmalgamate ws hw A s hs hA).isIntegralAt_mutation_iff
            ⟨a, k⟩ (i := w.bfzExchangeableEmb l)).mpr
            (w.bfzExchangeableEmb_apply l ▸ isIntegralAt_bfzFlattenAmalgamate ws hw A s hs hA l)
          simpa [bfzFlattenAmalgamate, hmut] using hint) := by
  rw [← bfzQuiver_of_flatten_eq ws hw A s hs hA]
  exact WeightedIceQuiver.mutation_defrost_amalgamate
    (fun b : Fin ws.length ↦ ws[(b : ℕ)].bfzExchangeableEmb)
    (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw)
    (fun b ↦ ws[(b : ℕ)].bfzQuiver A s hs hA)
    (fun v ↦ s (bfzLetter w v).1) (fun v ↦ hs (bfzLetter w v).1)
    (fun b v ↦ by simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst ws hw])
    (bfzBlockMutableEmb ws hw) w.bfzExchangeableEmb
    (bfzBlockMutableEmb_row ws hw)
    (fun l _ ↦ w.bfzExchangeableEmb_apply l ▸
      isIntegralAt_bfzFlattenAmalgamate ws hw A s hs hA l)
    a k

/-- Mutating `w.bfzQuiver` at an exchangeable vertex of block `a` leaves every `fullMatrix` row
outside the image of block `a` unchanged. -/
theorem fullMatrix_mutation_bfzQuiver_of_flatten_eq_of_notMem_range_row
    (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)} (hw : ws.flatten = w)
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (a : Fin ws.length)
    (k : {k : Fin (r + ws[(a : ℕ)].length) // IsBfzExchangeable ws[(a : ℕ)] k})
    {x : Fin (r + w.length)} (hx : x ∉ Set.range (bfzBlockEmb ws hw a))
    (y : Fin (r + w.length)) :
    ((w.bfzQuiver A s hs hA).mutation (bfzBlockMutableEmb ws hw ⟨a, k⟩)).fullMatrix x y =
      (w.bfzQuiver A s hs hA).fullMatrix x y := by
  rw [← bfzQuiver_of_flatten_eq ws hw A s hs hA, ← WeightedIceQuiver.defrost_mutation,
    WeightedIceQuiver.fullMatrix_defrost, WeightedIceQuiver.fullMatrix_defrost,
    bfzFlattenAmalgamate]
  exact WeightedIceQuiver.fullMatrix_mutation_amalgamate_apply_of_notMem_range_row
    (fun b : Fin ws.length ↦ ws[(b : ℕ)].bfzExchangeableEmb)
    (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw)
    (fun b ↦ ws[(b : ℕ)].bfzQuiver A s hs hA)
    (fun v ↦ s (bfzLetter w v).1) (fun v ↦ hs (bfzLetter w v).1)
    (fun b v ↦ by simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst ws hw])
    a k hx y

/-- Mutating `w.bfzQuiver` at an exchangeable vertex of block `a` leaves every `fullMatrix` column
outside the image of block `a` unchanged. -/
theorem fullMatrix_mutation_bfzQuiver_of_flatten_eq_of_notMem_range_col
    (ws : List (List (Fin r × Bool))) {w : List (Fin r × Bool)} (hw : ws.flatten = w)
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (a : Fin ws.length)
    (k : {k : Fin (r + ws[(a : ℕ)].length) // IsBfzExchangeable ws[(a : ℕ)] k})
    (x : Fin (r + w.length)) {y : Fin (r + w.length)}
    (hy : y ∉ Set.range (bfzBlockEmb ws hw a)) :
    ((w.bfzQuiver A s hs hA).mutation (bfzBlockMutableEmb ws hw ⟨a, k⟩)).fullMatrix x y =
      (w.bfzQuiver A s hs hA).fullMatrix x y := by
  rw [← bfzQuiver_of_flatten_eq ws hw A s hs hA, ← WeightedIceQuiver.defrost_mutation,
    WeightedIceQuiver.fullMatrix_defrost, WeightedIceQuiver.fullMatrix_defrost,
    bfzFlattenAmalgamate]
  exact WeightedIceQuiver.fullMatrix_mutation_amalgamate_apply_of_notMem_range_col
    (fun b : Fin ws.length ↦ ws[(b : ℕ)].bfzExchangeableEmb)
    (bfzBlockEmb ws hw) (bfzBlock_disjoint ws hw)
    (fun b ↦ ws[(b : ℕ)].bfzQuiver A s hs hA)
    (fun v ↦ s (bfzLetter w v).1) (fun v ↦ hs (bfzLetter w v).1)
    (fun b v ↦ by simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst ws hw])
    a k x hy

end FiniteConcat

section BinaryAndTernary

variable {r : ℕ}

/-- Defrosting the interior boundary vertices of the amalgamation of `Q(w₁)` and `Q(w₂)`
recovers `(w₁ ++ w₂).bfzQuiver`. -/
theorem bfzQuiver_append (w₁ w₂ : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzFlattenAmalgamate [w₁, w₂] (by simp) A s hs hA).defrost
        (bfzBlockMutableEmb [w₁, w₂] (by simp)) (w₁ ++ w₂).bfzExchangeableEmb
        (bfzBlockMutableEmb_row [w₁, w₂] (by simp))
        (fun k _ ↦ (w₁ ++ w₂).bfzExchangeableEmb_apply k ▸
          isIntegralAt_bfzFlattenAmalgamate [w₁, w₂] (by simp) A s hs hA k) =
      (w₁ ++ w₂).bfzQuiver A s hs hA :=
  bfzQuiver_of_flatten_eq [w₁, w₂] (by simp) A s hs hA

/-- Mutating `(w₁ ++ w₂).bfzQuiver` at an exchangeable vertex of either factor `a : Fin 2`
agrees with mutating that factor before amalgamating and defrosting. -/
theorem mutation_bfzQuiver_append (w₁ w₂ : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (a : Fin 2)
    (k : {k : Fin (r + ([w₁, w₂][(a : ℕ)]).length) //
      IsBfzExchangeable ([w₁, w₂][(a : ℕ)]) k}) :
    ((w₁ ++ w₂).bfzQuiver A s hs hA).mutation
        (bfzBlockMutableEmb [w₁, w₂] (by simp) ⟨a, k⟩) =
      (WeightedIceQuiver.amalgamate
          (fun b : Fin 2 ↦ ([w₁, w₂][(b : ℕ)]).bfzExchangeableEmb)
          (bfzBlockEmb [w₁, w₂] (by simp)) (bfzBlock_disjoint [w₁, w₂] (by simp))
          (Function.update (fun b ↦ ([w₁, w₂][(b : ℕ)]).bfzQuiver A s hs hA) a
            ((([w₁, w₂][(a : ℕ)]).bfzQuiver A s hs hA).mutation k))
          (fun v ↦ s (bfzLetter (w₁ ++ w₂) v).1) (fun v ↦ hs (bfzLetter (w₁ ++ w₂) v).1)
          (fun b v ↦ by
            rw [bfzLetter_bfzBlockEmb_fst]
            by_cases hba : b = a
            · subst hba; simp [weight_bfzQuiver]
            · simp [hba, weight_bfzQuiver])).defrost
        (bfzBlockMutableEmb [w₁, w₂] (by simp)) (w₁ ++ w₂).bfzExchangeableEmb
        (bfzBlockMutableEmb_row [w₁, w₂] (by simp))
        (fun l _ ↦ by
          have hmut := WeightedIceQuiver.mutation_amalgamate
            (fun b : Fin 2 ↦ ([w₁, w₂][(b : ℕ)]).bfzExchangeableEmb)
            (bfzBlockEmb [w₁, w₂] (by simp)) (bfzBlock_disjoint [w₁, w₂] (by simp))
            (fun b ↦ ([w₁, w₂][(b : ℕ)]).bfzQuiver A s hs hA)
            (fun v ↦ s (bfzLetter (w₁ ++ w₂) v).1) (fun v ↦ hs (bfzLetter (w₁ ++ w₂) v).1)
            (fun b v ↦ by simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst])
            a k
          have hint :=
            ((bfzFlattenAmalgamate [w₁, w₂] (by simp) A s hs hA).isIntegralAt_mutation_iff
              ⟨a, k⟩ (i := (w₁ ++ w₂).bfzExchangeableEmb l)).mpr
            ((w₁ ++ w₂).bfzExchangeableEmb_apply l ▸
              isIntegralAt_bfzFlattenAmalgamate [w₁, w₂] (by simp) A s hs hA l)
          simpa [bfzFlattenAmalgamate, hmut] using hint) :=
  mutation_bfzQuiver_of_flatten_eq [w₁, w₂] (by simp) A s hs hA a k

/-- Defrosting the interior boundary vertices of the amalgamation of `Q(u)`, `Q(v)`, and `Q(w)`
recovers `(u ++ v ++ w).bfzQuiver`. -/
theorem bfzQuiver_append_append (u v w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzFlattenAmalgamate [u, v, w] (by simp) A s hs hA).defrost
        (bfzBlockMutableEmb [u, v, w] (by simp)) (u ++ v ++ w).bfzExchangeableEmb
        (bfzBlockMutableEmb_row [u, v, w] (by simp))
        (fun k _ ↦ (u ++ v ++ w).bfzExchangeableEmb_apply k ▸
          isIntegralAt_bfzFlattenAmalgamate [u, v, w] (by simp) A s hs hA k) =
      (u ++ v ++ w).bfzQuiver A s hs hA :=
  bfzQuiver_of_flatten_eq [u, v, w] (by simp) A s hs hA

/-- Mutating `Q(u ++ v ++ w)` at an exchangeable vertex of `v` agrees with mutating `Q(v)`
before amalgamating `Q(u)`, `Q(v)`, and `Q(w)` and defrosting. -/
theorem mutation_bfzQuiver_subword (u v w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (k : {k : Fin (r + v.length) // IsBfzExchangeable v k}) :
    ((u ++ v ++ w).bfzQuiver A s hs hA).mutation
        (bfzBlockMutableEmb [u, v, w] (by simp) ⟨1, k⟩) =
      (WeightedIceQuiver.amalgamate
          (fun b : Fin 3 ↦ ([u, v, w][(b : ℕ)]).bfzExchangeableEmb)
          (bfzBlockEmb [u, v, w] (by simp)) (bfzBlock_disjoint [u, v, w] (by simp))
          (Function.update (fun b ↦ ([u, v, w][(b : ℕ)]).bfzQuiver A s hs hA) 1
            ((([u, v, w][1]).bfzQuiver A s hs hA).mutation k))
          (fun x ↦ s (bfzLetter (u ++ v ++ w) x).1) (fun x ↦ hs (bfzLetter (u ++ v ++ w) x).1)
          (fun b x ↦ by
            rw [bfzLetter_bfzBlockEmb_fst]
            by_cases hba : b = 1
            · subst hba; simp [weight_bfzQuiver]
            · simp [hba, weight_bfzQuiver])).defrost
        (bfzBlockMutableEmb [u, v, w] (by simp)) (u ++ v ++ w).bfzExchangeableEmb
        (bfzBlockMutableEmb_row [u, v, w] (by simp))
        (fun l _ ↦ by
          have hmut := WeightedIceQuiver.mutation_amalgamate
            (fun b : Fin 3 ↦ ([u, v, w][(b : ℕ)]).bfzExchangeableEmb)
            (bfzBlockEmb [u, v, w] (by simp)) (bfzBlock_disjoint [u, v, w] (by simp))
            (fun b ↦ ([u, v, w][(b : ℕ)]).bfzQuiver A s hs hA)
            (fun x ↦ s (bfzLetter (u ++ v ++ w) x).1) (fun x ↦ hs (bfzLetter (u ++ v ++ w) x).1)
            (fun b x ↦ by simp [weight_bfzQuiver, bfzLetter_bfzBlockEmb_fst])
            1 k
          have hint :=
            ((bfzFlattenAmalgamate [u, v, w] (by simp) A s hs hA).isIntegralAt_mutation_iff
              ⟨1, k⟩ (i := (u ++ v ++ w).bfzExchangeableEmb l)).mpr
            ((u ++ v ++ w).bfzExchangeableEmb_apply l ▸
              isIntegralAt_bfzFlattenAmalgamate [u, v, w] (by simp) A s hs hA l)
          simpa [bfzFlattenAmalgamate, hmut] using hint) :=
  mutation_bfzQuiver_of_flatten_eq [u, v, w] (by simp) A s hs hA 1 k

/-- Mutating `Q(u ++ v ++ w)` at an exchangeable vertex of `v` leaves every `fullMatrix` row
outside the image of `Q(v)` unchanged. -/
theorem fullMatrix_mutation_bfzQuiver_subword_of_notMem_range_row
    (u v w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (k : {k : Fin (r + v.length) // IsBfzExchangeable v k})
    {x : Fin (r + (u ++ v ++ w).length)}
    (hx : x ∉ Set.range (bfzBlockEmb [u, v, w] (by simp) 1))
    (y : Fin (r + (u ++ v ++ w).length)) :
    (((u ++ v ++ w).bfzQuiver A s hs hA).mutation
        (bfzBlockMutableEmb [u, v, w] (by simp) ⟨1, k⟩)).fullMatrix x y =
      ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix x y :=
  fullMatrix_mutation_bfzQuiver_of_flatten_eq_of_notMem_range_row
    [u, v, w] (by simp) A s hs hA 1 k hx y

/-- Mutating `Q(u ++ v ++ w)` at an exchangeable vertex of `v` leaves every `fullMatrix` column
outside the image of `Q(v)` unchanged. -/
theorem fullMatrix_mutation_bfzQuiver_subword_of_notMem_range_col
    (u v w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (k : {k : Fin (r + v.length) // IsBfzExchangeable v k})
    (x : Fin (r + (u ++ v ++ w).length)) {y : Fin (r + (u ++ v ++ w).length)}
    (hy : y ∉ Set.range (bfzBlockEmb [u, v, w] (by simp) 1)) :
    (((u ++ v ++ w).bfzQuiver A s hs hA).mutation
        (bfzBlockMutableEmb [u, v, w] (by simp) ⟨1, k⟩)).fullMatrix x y =
      ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix x y :=
  fullMatrix_mutation_bfzQuiver_of_flatten_eq_of_notMem_range_col
    [u, v, w] (by simp) A s hs hA 1 k x hy

end BinaryAndTernary

end List
